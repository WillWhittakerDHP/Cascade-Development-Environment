/-!
Checked 2026-12-11 (critic-1, B030): with `import Research.B030.ExampleNoEar` and
`#check @Research.B030.JoinInterface.NoEar.realized`, Lean reports
"Unknown identifier `Research.B030.JoinInterface.NoEar.realized`". The witnesses live in
`Research.B030.NoEar` and `Research.B030.Windows` (see `CitedNames.lean`).
The failing check is kept here only as this note, so the workspace compiles.
-/
