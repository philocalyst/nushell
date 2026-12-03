//! Tables that completion sources answer with (`@source.column`): named columns of words, one
//! row per candidate. A `const` table is one; so is what a provider's pipeline ends in.

use std::fmt;

/// The most rows a table may hold.
pub const MAX_ROWS: usize = 4096;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TableError {
    /// Column names must be distinct and not empty.
    Columns,
    /// More than [`MAX_ROWS`] rows.
    Rows,
    /// This row has a different number of cells than there are columns.
    Row(usize),
}

impl fmt::Display for TableError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Columns => f.write_str("table columns must be distinct, non-empty names"),
            Self::Rows => write!(f, "table exceeds {MAX_ROWS} rows"),
            Self::Row(r) => write!(f, "row {r} does not have one cell per column"),
        }
    }
}

impl std::error::Error for TableError {}

/// Named columns of words.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Table {
    columns: Vec<String>,
    rows: Vec<Vec<String>>,
}

impl Table {
    pub fn new(
        columns: Vec<String>,
        rows: impl IntoIterator<Item = Vec<String>>,
    ) -> Result<Self, TableError> {
        let distinct =
            (columns.iter().enumerate()).all(|(i, c)| !c.is_empty() && !columns[..i].contains(c));
        if !distinct {
            return Err(TableError::Columns);
        }
        let mut out = Vec::new();
        for (i, row) in rows.into_iter().enumerate() {
            if i == MAX_ROWS {
                return Err(TableError::Rows);
            }
            if row.len() != columns.len() {
                return Err(TableError::Row(i));
            }
            out.push(row);
        }
        Ok(Self { columns, rows: out })
    }

    pub fn columns(&self) -> &[String] {
        &self.columns
    }

    /// The position of column `name`.
    pub fn column(&self, name: &str) -> Option<usize> {
        self.columns.iter().position(|c| c == name)
    }

    pub fn rows(&self) -> &[Vec<String>] {
        &self.rows
    }

    /// The cell of `row` in column `name`.
    pub fn cell<'t>(&'t self, row: &'t [String], name: &str) -> Option<&'t str> {
        row.get(self.column(name)?).map(String::as_str)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tables_check_their_shape() {
        let cols = |names: &[&str]| names.iter().map(|n| (*n).to_owned()).collect::<Vec<_>>();
        assert_eq!(
            Table::new(cols(&["a", "a"]), []).unwrap_err(),
            TableError::Columns
        );
        assert_eq!(
            Table::new(cols(&["a", "b"]), [cols(&["1"])]).unwrap_err(),
            TableError::Row(0)
        );
        let table = Table::new(cols(&["ext", "codec"]), [cols(&["webm", "libvpx"])]).expect("ok");
        assert_eq!(table.cell(&table.rows()[0], "codec"), Some("libvpx"));
    }
}
