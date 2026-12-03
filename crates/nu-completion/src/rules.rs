//! Option presence constraints, evaluated cleanly: the cardinality of an `extern`'s groups
//! (`(--a | --b)`, `( … )?`, `( … )+`) and `where { at-most-one [...] ... }`.

use crate::spec::{Rule, RuleKind, Spec};
use std::collections::BTreeSet;

pub type Claim<'s> = (RuleKind, Vec<&'s str>);

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Standing<'s> {
    pub broken: BTreeSet<Claim<'s>>,
    pub missing: BTreeSet<Claim<'s>>,
    pub selected: Vec<(Vec<&'s str>, &'s str)>,
}

impl Spec {
    /// Evaluate every presence rule against the option slots written in order.
    pub fn standing<'s>(&'s self, written: &[usize]) -> Standing<'s> {
        let present: BTreeSet<usize> = written.iter().copied().collect();
        let mut out = Standing::default();
        for rule in self.rules() {
            let group = self.names(&rule.group);
            let hits: Vec<usize> = rule
                .group
                .iter()
                .copied()
                .filter(|s| present.contains(s))
                .collect();
            let there = self.names(&hits);
            match rule.kind {
                RuleKind::AtMostOne | RuleKind::Excludes | RuleKind::ExactlyOne
                    if hits.len() > 1 =>
                {
                    out.broken.insert((rule.kind, there));
                }
                RuleKind::ExactlyOne | RuleKind::AtLeastOne if hits.is_empty() => {
                    out.missing.insert((rule.kind, group));
                }
                RuleKind::Requires if hits.as_slice() == &rule.group[..1] => {
                    out.missing.insert((rule.kind, group));
                }
                RuleKind::Overrides => {
                    if let Some(&winner) = written.iter().rev().find(|s| hits.contains(s)) {
                        out.selected
                            .push((group, self.slots()[winner].name.as_str()));
                    }
                }
                RuleKind::Terminal if !hits.is_empty() => {
                    let mut others: Vec<&str> = written
                        .iter()
                        .copied()
                        .filter(|s| !hits.contains(s))
                        .map(|s| self.slots()[s].name.as_str())
                        .collect();
                    others.sort_unstable();
                    others.dedup();
                    if hits.len() > 1 || !others.is_empty() {
                        out.broken
                            .insert((rule.kind, there.into_iter().chain(others).collect()));
                    }
                }
                _ => {}
            }
        }
        out
    }

    /// Whether adding `candidate` option slot to `written` introduces a new hard rule violation,
    /// returning the blocking rule and the conflicting written slot name if so.
    pub fn blocked_by<'s>(
        &'s self,
        written: &[usize],
        candidate: usize,
    ) -> Option<(&'s Rule, &'s str)> {
        let before = self.standing(written);
        let mut next = written.to_vec();
        next.push(candidate);
        let after = self.standing(&next);
        let (kind, group) = after.broken.difference(&before.broken).next()?;
        let cand_name = self.slots()[candidate].name.as_str();
        let rule = (self.rules().iter())
            .find(|r| r.kind == *kind && r.group.contains(&candidate))
            .or_else(|| self.rules().iter().find(|r| r.kind == *kind))?;
        let other = (group.iter().copied())
            .find(|&n| n != cand_name)
            .unwrap_or(cand_name);
        Some((rule, other))
    }
}

#[cfg(test)]
mod tests {
    use crate::spec::{Rule, RuleKind, Slot, Spec};

    #[test]
    fn at_least_one_is_missing_until_one_is_given() {
        let slots = ["-e", "-f", "-v"]
            .map(|n| Slot::option(n, None, true))
            .to_vec();
        let mut spec = Spec::of_signature(vec!["grep".into()], slots);
        spec.add_rule(Rule::new(RuleKind::AtLeastOne, vec![0, 1]).labelled("(-e | -f)+"));
        assert_eq!(spec.standing(&[2]).missing.len(), 1);
        let both = spec.standing(&[0, 1]);
        assert!(both.missing.is_empty() && both.broken.is_empty());
    }
}
