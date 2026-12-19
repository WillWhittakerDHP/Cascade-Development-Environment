/-! SHA-256 of the four reviewed split originals (CE-11, banker-15). Plain computation, no Cascade import. -/

namespace SplitHash

def K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

def rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

def hex32 (x : UInt32) : String :=
  let s := String.mk (Nat.toDigits 16 x.toNat)
  "".pushn '0' (8 - s.length) ++ s

def sha256 (msg : ByteArray) : String := Id.run do
  let ml := msg.size
  let mut data := msg.push 0x80
  while data.size % 64 != 56 do
    data := data.push 0
  let bitLen : UInt64 := ml.toUInt64 * 8
  for i in [0:8] do
    data := data.push ((bitLen >>> (UInt64.ofNat ((7 - i) * 8))).toUInt8)
  let mut h : Array UInt32 := #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
  for chunk in [0:data.size / 64] do
    let mut w : Array UInt32 := #[]
    for t in [0:16] do
      let b := chunk * 64 + t * 4
      w := w.push ((data.get! b).toUInt32 <<< 24 ||| (data.get! (b+1)).toUInt32 <<< 16 |||
        (data.get! (b+2)).toUInt32 <<< 8 ||| (data.get! (b+3)).toUInt32)
    for t in [16:64] do
      let s0 := rotr w[t-15]! 7 ^^^ rotr w[t-15]! 18 ^^^ (w[t-15]! >>> 3)
      let s1 := rotr w[t-2]! 17 ^^^ rotr w[t-2]! 19 ^^^ (w[t-2]! >>> 10)
      w := w.push (w[t-16]! + s0 + w[t-7]! + s1)
    let mut a := h[0]!
    let mut b := h[1]!
    let mut c := h[2]!
    let mut d := h[3]!
    let mut e := h[4]!
    let mut f := h[5]!
    let mut g := h[6]!
    let mut hh := h[7]!
    for t in [0:64] do
      let S1 := rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25
      let ch := (e &&& f) ^^^ ((~~~ e) &&& g)
      let temp1 := hh + S1 + ch + K[t]! + w[t]!
      let S0 := rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let temp2 := S0 + maj
      hh := g
      g := f
      f := e
      e := d + temp1
      d := c
      c := b
      b := a
      a := temp1 + temp2
    h := #[h[0]! + a, h[1]! + b, h[2]! + c, h[3]! + d, h[4]! + e, h[5]! + f, h[6]! + g, h[7]! + hh]
  return h.foldl (fun acc x => acc ++ hex32 x) ""

def hashStr (s : String) : String := sha256 s.toUTF8

-- known-answer tests
#eval hashStr "abc"  -- ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad
#eval hashStr ""     -- e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855
#eval hashStr "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq" -- 248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1

def c3_017 : String := "During a combustion check, a technician samples the flue of a central forced-air furnace and of a natural-draft water heater in the same house after warm-up. Each analyzer reading is 150 ppm CO as measured, with 10.0% O2 in the sample. The technician converts to air-free CO with CO_air-free = CO_measured x 20.9 / (20.9 - O2%).\n\nStipulated: The action limits used are air-free values from a Building America webinar, based on the appliances' ANSI certification limits: 400 ppm for a central furnace of any category and 200 ppm for a water heater. The sampling probe was properly located and the appliances at steady state.\n\nQuestion: (a) What is the air-free CO of each reading, and how does each appliance stand against its limit? (b) Why does the conversion matter, and what would 150 ppm measured at 16.0% O2 imply for the same furnace? (c) Does a pass at the flue show that CO is not reaching the living space?\n\nGrounding: Observed — none. Reported — none. Established — Building America webinar (Brand and Bohac, 2015), slide 'CO is Within Limits': air-free limits by appliance type. Stipulated — readings, formula, steady state. Unknown — spillage at the draft hood."

def c3_022 : String := "In January an inspector finds frost on the underside of the roof sheathing in a patch around the B-vent chimney in a one-storey house's attic. Four feet below the roof penetration, two vent sections have pulled apart by about an inch. The 80% gas furnace in the hall closet below runs normally and is quiet. A CO alarm on the first floor has not sounded.\n\nStipulated: The furnace is a fan-assisted (draft inducer) 80% unit on that B-vent; flue gas leaves the furnace at about 300 F with water vapor; attic air is about 15 F. Roof deck frost is confined to the area around the vent. The house has no depressurization from exhaust fans.\n\nQuestion: (a) Where do flue gases go at the gap, and what happens to their moisture? (b) Why can the furnace appear to run normally, and what would you measure to say whether occupants are exposed? (c) What changes in your answer on a windy day versus a calm one?\n\nGrounding: Observed — none. Reported — none. Established — a CPSC review of in-depth CO incident investigations (2012) reports disconnected or blocked vents as the primary failure mode in more than a third of the 83 in-scope cases. Stipulated — all house observations and temperatures. Unknown — CO at the furnace, attic ventilation."

def h1_016 : String := "A heat pump water heater produces condensate from the air it cools. Its manual requires a condensate line pitched downward at least 1/8 inch per foot, a pump rated no less than 2 gallons per day where no drain is available, and says not to discharge condensate into the water heater's drain pan. Stipulated: in one installation the condensate tube has been run into the drain pan, which also has a water sensor that sounds an alarm when wet.\n\nQuestion: What does the pan's sensor and the pan's water level now tell an occupant about a tank or relief-valve leak, and why does it matter that condensate is produced on most days the compressor runs?\n\nGrounding: Observed — none; Reported — none; Established — Rheem: slope ≥1/8 in/ft; pump ≥2 gal/day; no condensate into the drain pan; condensate is not acidic; Stipulated — the pan sensor and the routing; Unknown — daily condensate volume in this space."

def r7_017 : String := "A 1950s house has a block basement with a damp patch low on the interior north wall. It is present in dry weather, grows through the heating season and is dry in summer. A condensing furnace stands beside that wall. Its condensate pump discharges through 3/8-inch tubing that rises, runs about 3 ft concealed inside the wall, passes through the rim joist, and ends at grade 8 inches from the foundation in frozen soil.\n\nStipulated: An overnight meter check with every fixture off shows no register movement. The patch bears no relation to rain. It is strongest in the coldest weeks. The gutters and downspouts are clear, with the downspout 4 ft from this wall.\n\nQuestion: (a) Which water sources fit a patch that follows the heating season rather than rain, and which do not? (b) What single observation at the pump and at the tubing's outdoor end would best separate a blocked or leaking line from an unblocked discharge soaking the foundation?\n\nGrounding: Observed — none. Reported — none. Established — University of Minnesota Extension names grading, gutters and downspouts and drainage as rain-related basement water sources; one manufacturer's pump manual says that pump is for indoor use only. Stipulated — house and readings. Unknown — tubing joint types."

#eval ("CP03-C3-017", hashStr c3_017, c3_017.toUTF8.size)
#eval ("CP03-C3-022", hashStr c3_022, c3_022.toUTF8.size)
#eval ("CP02-H1-016", hashStr h1_016, h1_016.toUTF8.size)
#eval ("CP03-R7-017", hashStr r7_017, r7_017.toUTF8.size)

end SplitHash
