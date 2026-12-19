import Lean.Data.Json
open Lean

-- reviewer-5 (CE-11): mechanical diff of the r6 draft against the stored text of CB-20261209-fb9f2b
def stored : String := "An engineer's investigation report (J. Hoffman, JLC, 2010): a new house in Michigan's Upper Peninsula, finished in fall 2005, was designed with a vented cathedral ceiling, but low-density open-cell spray foam was applied directly to the roof sheathing with no vent space. By January 2006 large ice buildups lined most roof edges and water leaked inside. The roof sections over unheated areas of the house had no ice. Infrared photos with no snow on the roof showed roof surface temperatures uniform within 3 or 4 F. Foam sampled at the garage wall measured about R-3.2 per inch. The author estimated the roof's overall effective R-value at 30, plus or minus 4, a little under Michigan's R-38 requirement.\n\nStipulated: nothing beyond the reported facts.\n\nQuestion: (a) What do the ice pattern and the infrared result say about where the melting heat comes from and whether insulation voids explain it? (b) The R-value shortfall is modest; what else about this assembly could still let snow melt at well below freezing, and how would you check?\n\nGrounding: Observed — none by the writer. Reported — Hoffman's measurements as above. Established — Hoffman's own modelling: with 4 in. of snow, melting began above about 10 F outdoors, against about 32 F for a properly vented roof. Stipulated — none. Unknown — interior humidity; framing fraction."

def before : String := "Established — Hoffman's own modelling: with 4 in. of snow, melting began above about 10 F outdoors, against about 32 F for a properly vented roof."
def after : String := "Reported (modelled by Hoffman) — in his model, with 4 in. of snow, melting began above about 10 F outdoors, against about 32 F for a properly vented roof."

def check (path : String) : IO Unit := do
  let s ← IO.FS.readFile path
  let j ← IO.ofExcept (Json.parse s)
  let o ← IO.ofExcept (j.getObjValAs? String "original")
  let c ← IO.ofExcept (j.getObjValAs? String "corrects")
  let occ := (stored.splitOn before).length - 1
  IO.println s!"{path}: before occurs {occ}x in stored; original == stored.replace = {o == stored.replace before after}; original == stored = {o == stored}; corrects = {c}; len stored {stored.length} draft {o.length}"
  for k in ["complexity","difficulty","scale","source_channel","source_ref","domains"] do
    IO.println s!"  {k}: {(j.getObjValD k).compress}"

-- the lean sandbox cannot read workspace files, so the draft's `original` is copied here from file_read of r6/correction.json
def draft : String := "An engineer's investigation report (J. Hoffman, JLC, 2010): a new house in Michigan's Upper Peninsula, finished in fall 2005, was designed with a vented cathedral ceiling, but low-density open-cell spray foam was applied directly to the roof sheathing with no vent space. By January 2006 large ice buildups lined most roof edges and water leaked inside. The roof sections over unheated areas of the house had no ice. Infrared photos with no snow on the roof showed roof surface temperatures uniform within 3 or 4 F. Foam sampled at the garage wall measured about R-3.2 per inch. The author estimated the roof's overall effective R-value at 30, plus or minus 4, a little under Michigan's R-38 requirement.\n\nStipulated: nothing beyond the reported facts.\n\nQuestion: (a) What do the ice pattern and the infrared result say about where the melting heat comes from and whether insulation voids explain it? (b) The R-value shortfall is modest; what else about this assembly could still let snow melt at well below freezing, and how would you check?\n\nGrounding: Observed — none by the writer. Reported — Hoffman's measurements as above. Reported (modelled by Hoffman) — in his model, with 4 in. of snow, melting began above about 10 F outdoors, against about 32 F for a properly vented roof. Stipulated — none. Unknown — interior humidity; framing fraction."

#eval s!"occurrences {(stored.splitOn before).length - 1}; draft == stored.replace = {draft == stored.replace before after}; draft == stored = {draft == stored}; lens {stored.length} {draft.length}"
