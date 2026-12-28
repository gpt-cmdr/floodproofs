//! JSON text. `{:?}` prints the shortest decimal that reads back as the same double.

pub fn num(v: f64) -> String {
    assert!(v.is_finite(), "a record holds a number that is not finite");
    format!("{v:?}")
}

pub fn list(items: impl IntoIterator<Item = String>) -> String {
    format!("[{}]", items.into_iter().collect::<Vec<_>>().join(","))
}

pub fn nums(values: &[f64]) -> String {
    list(values.iter().map(|v| num(*v)))
}

pub fn ints(values: &[usize]) -> String {
    list(values.iter().map(ToString::to_string))
}

pub fn pairs(rows: &[[f32; 2]]) -> String {
    list(rows.iter().map(|r| nums(&[f64::from(r[0]), f64::from(r[1])])))
}
