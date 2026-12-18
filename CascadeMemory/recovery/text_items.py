"""Text stage (CE-35), what each record contains: the things a consolidation must not lose.

A record's body is read block by block (text_md.blocks). A block is an item of a type when a conventional marker
says so: a label at its start ("**Scope.**", "Proof sketch:", "Open:"), the heading it sits under, or a phrase
("we call", "counterexample", "not yet proved"). One block can be several things at once. Nothing here understands
the mathematics: a claim stated without a marker is counted only as a lead paragraph or as unmarked prose, and the
totals say how much prose no marker claimed.

Standard library only."""
import re

import text_md as md
import text_residue as residue

TYPES = ("claim", "definition", "example", "counterexample", "qualification", "proof", "alternative_proof",
         "unfinished", "open_question", "objection", "reply", "dependency")


def label(words):
    """A label at the start of a block: optional list/emphasis marks, the word, then . : or the closing marks."""
    return re.compile(r"^\W{0,6}(?:" + words + r")\b[^.:*\n]{0,60}?\**\s*[.:·—–]", re.I)


LABELS = {
    "claim": label(r"Claims?|Theorems?|Lemmas?|Propositions?|Corollar(?:y|ies)|Results?|Criteri(?:on|a)|Statements?|"
                   r"Facts?|Proved|Formal(?: statements?)?|Consequences?|Findings?|Conjectures?|Hypothes[ie]s|"
                   r"Argued|Conjectured|Established|Known|What is known|Characteri[sz]ation|Equivalence|"
                   r"Converse|Bridge|Main result"),
    "definition": label(r"Definitions?|Setting|Notation|Terminology|Vocabulary|Model|Setup|Set-up|Conventions?"),
    "example": label(r"Examples?|Instances?|Special cases?|Illustrations?|Worked example|Cases?|Case-bank material"),
    "counterexample": label(r"Counter-?examples?|Counter-?instances?|Separations?|Separating examples?|"
                            r"Failed converse|The converse fails|Witness(?:es)?|Non-examples?|Obstructions?"),
    "qualification": label(r"Scope|Not claimed|Not established|Not affected|Not shown|Limits?|Limitations?|"
                           r"Caveats?|Qualifications?|Standing|Status|Coverage|Warrant|Grade|Domain caveat|"
                           r"Assumptions?|Shared modeling assumptions|Evidence status|Restrictions?|Reading"),
    "proof": label(r"Proofs?|Proof sketch|Sketch|Argument|Why|Derivation|Reason|Justification|Verification"),
    "alternative_proof": label(r"Alternative (?:proof|argument|derivation)|Second proof|Another proof|"
                               r"Other proofs?"),
    "unfinished": label(r"Remaining(?: obligations?| work)?|To do|TODO|Unfinished|Not yet|Gaps?|A second gap|"
                        r"Formali[sz]ation target|Next|Residual|Residuals|Outstanding"),
    "open_question": label(r"Open(?: questions?| problems?| for the Owner)?|Questions?|Asked|"
                           r"What would decide it|Unresolved|Discriminator|Live rivals"),
    "objection": label(r"Objections?|Challenges?|Criticisms?|Against|Difficult(?:y|ies)|Problems?|"
                       r"A tempting criterion is wrong|Rival readings?"),
    "reply": label(r"Repl(?:y|ies)|Responses?|Rejoinders?|Answers?|Repairs?|Remed(?:y|ies)|Resolution|"
                   r"Corrected(?: tracing)?|Correction|Amendment"),
    "dependency": label(r"Depends on|Dependenc(?:y|ies)|Requires|Rests on|Uses|Builds on|Prerequisites?|"
                        r"Consequence for earlier work|Related(?: weakenings)?|Connections?|Where this sits"),
}
SECTIONS = {
    "claim": re.compile(r"^\W*(?:claims?|results?|statements?|theorems?|main result|what is known|findings?)\b", re.I),
    "definition": re.compile(r"^\W*(?:definitions?|setting|notation|vocabulary|terminology|model)\b", re.I),
    "example": re.compile(r"^\W*(?:examples?|instances?|worked examples?|cases?|the linear instance)\b", re.I),
    "counterexample": re.compile(r"^\W*(?:counter-?examples?|separating examples?|separations?)\b", re.I),
    "qualification": re.compile(r"^\W*(?:scope|limits?|limitations?|caveats?|qualifications?|evidence status|"
                                r"not claimed|reading)\b", re.I),
    "proof": re.compile(r"^\W*(?:proofs?|proof sketch|argument|derivation)\b", re.I),
    "unfinished": re.compile(r"^\W*(?:remaining|unfinished|gaps?|formali[sz]ation target|to do|next steps?)\b", re.I),
    "open_question": re.compile(r"^\W*(?:open|questions?|unresolved)\b", re.I),
    "objection": re.compile(r"^\W*(?:objections?|challenges?|criticisms?|difficult(?:y|ies))\b", re.I),
    "reply": re.compile(r"^\W*(?:repl(?:y|ies)|responses?|repairs?|remed(?:y|ies))\b", re.I),
    "dependency": re.compile(r"^\W*(?:depends on|dependenc(?:y|ies)|connections?|relation to|where this sits|"
                             r"prerequisites?)\b", re.I),
}
PHRASES = {
    "definition": re.compile(
        r"\b[Ww]e (?:call|say|write|define|denote|name)\b|\bis (?:called|defined|said to be)\b|\bare (?:called|"
        r"defined|said to be)\b|\b[Cc]all (?:an?|the|this|such)\b|"
        r"\b[Ss]ay (?:that )?(?:an?|the)\b[^.]{0,80}\b(?:is|are)"
        r"\b|\b[Dd]efine\b|\bby (?:an?|the) [^.]{3,40} we mean\b|\bmeans that\b|\bstands for\b|\b[Ww]rite\b[^.]{1,60}"
        r"\bfor\b|:=|\bDefinition\b|\b(?:is|are) \*\*[^*]{2,60}\*\* (?:when|if|iff)\b|"
        r"\*\*[^*]{2,60}\*\* (?:is|are|means|when|if)\b"),
    "example": re.compile(r"\b[Ee]xamples?\b|\be\.g\.|\b[Ff]or (?:example|instance)\b|\b[Ii]llustrat\w+|"
                          r"\b[Ww]orked\b|\b[Ss]pecial cases?\b|\b[Ii]nstances? of\b|\ba bank case\b|"
                          r"\bcase \w+ shows\b"),
    "counterexample": re.compile(
        r"\b[Cc]ounter-?(?:example|instance|model)s?\b|\b[Ss]eparating (?:example|witness)\w*\b|"
        r"\b[Ww]itness(?:es|ed)?\b|\bconverse (?:fails|is false|does not hold)\b|\b(?:fails|false) (?:for|on|at|"
        r"when|in general|without)\b|\bincomparable\b"),
    "qualification": re.compile(
        r"\b[Oo]nly (?:for|when|if|at|on|in|under|over)\b|\bholds only\b|\brestricted to\b|\bnot a claim\b|"
        r"\b[Nn]ot claimed\b|\bnot (?:established|shown|covered|addressed|independent|re-?checked|a new result)\b|"
        r"\b[Pp]rovided (?:that )?\b|\b[Aa]ssum(?:es|ing|ed)\b|\b[Uu]nder the (?:assumption|hypothes[ie]s)\b|"
        r"\bat ground level\b|\b[Ss]cope\b|\bcaveat\b|\bqualif\w+|\bunless\b|\bexcept\b|\bbeyond\b[^.]{0,60}\bopen\b|"
        r"\bby analogy\b|\bnot by bridge\b|\bfor the encoded\b|\bno draws?\b|\bno (?:independent )?review\b|"
        r"\b[Pp]rovisional\b|\bsame commission\b|\bdoes not (?:hold|follow|imply|suffice|extend)\b|"
        r"\bnot (?:sufficient|necessary|equivalent)\b|\bno converse\b|\bis strict\b"),
    "proof": re.compile(
        r"\b[Pp]roof\b|\b[Ss]ketch\b|\bby induction\b|\b[Ii]t follows\b|\b[Hh]ence\b|\b[Tt]herefore\b|\b[Tt]hus\b|"
        r"\bbecause\b|\bsince\b[^.]{3,80},|\bQED\b|∎|\bsuppose\b[^.]{3,120}\bthen\b|\bSuppose\b|\bby contradiction\b|"
        r"\bargued (?:by|from|via)\b|\bderived from\b|\bfollows from\b"),
    "alternative_proof": re.compile(
        r"\b(?:alternative|second|another|different|independent|direct|shorter|other) (?:proof|argument|derivation|"
        r"route)\b|\balso follows from\b|\bproved (?:differently|independently|again)\b|\bproved independently\b|"
        r"\bre-?derived\b|\bindependently (?:proved|derived|found)\b"),
    "unfinished": re.compile(
        r"\bnot yet\b|\bremains? (?:open|to be|unproved|unchecked|unverified|unformali[sz]ed|unsettled)\b|"
        r"\b(?:is|are|stays?|left|still) open\b|\bTODO\b|\bunfinished\b|\bincomplete\b|\bnot (?:constructed|written|"
        r"formali[sz]ed|proved|proven|verified|built|examined|attempted|done|stated in Lean)\b|\bunproved\b|"
        r"\bto be (?:done|proved|checked|formali[sz]ed|written|settled)\b|\bno (?:Lean |formal )?proof\b|\bpending\b|"
        r"\bnot (?:been )?(?:checked|settled)\b|\bfuture work\b|\bconjectur(?:e|ed|al)\b|\bwould (?:need|require)\b"),
    "open_question": re.compile(r"\b[Oo]pen (?:question|problem)s?\b|\b[Ww]hether\b[^.?]{3,160}\b(?:is|remains) "
                                r"(?:open|unknown|not known)\b|\bis (?:unknown|not known)\b|\b[Ww]e do not know\b|"
                                r"\bunknown whether\b"),
    "objection": re.compile(
        r"\b[Oo]bject(?:s|ion|ions|ed)\b|\b[Nn]arrowed\b|\bNARROWED\b|\bFAILS\b|\b[Cc]hallenge[sd]?\b|"
        r"\b[Cc]ritic\S* (?:found|objects?|narrowed|showed|argued|doubted|notes?|proved)\b|\boverstate[sd]?\b|"
        r"\b[Dd]oubted\b|\b[Rr]efut(?:es|ed|ation)\b|\bconflat(?:es|ed|ion)s?\b|\b[Ee]rror\b|\bwrong\b|\bmistake\w*\b|"
        r"\bdoes not support\b|\bunjustified\b|\b[Cc]riticism\b"),
    "reply": re.compile(
        r"\b[Ii]n reply\b|\b[Rr]epl(?:y|ies|ied)\b|\b[Rr]epair(?:s|ed)?\b|\b[Aa]mend(?:ment|ed)s?\b|\bincorporated\b|"
        r"\b[Cc]orrect(?:ed|ion|ions)\b|\b[Rr]esponse\b|\bremed(?:y|ies|ied)\b|\bconcurs?\b"),
    "dependency": re.compile(
        r"\b[Dd]epends? on\b|\b[Rr]ests? on\b|\b[Rr]el(?:y|ies) on\b|\b[Bb]uilds? on\b|\b[Pp]resupposes?\b|"
        r"\b[Cc]arried from\b|\b[Dd]eriv(?:es|ed) from\b|\b[Ii]mports?\b|"
        r"\b(?:instance|corollary|special case|consequence|refinement|generali[sz]ation) of\b|\bfollows from\b"),
}
QUESTION = re.compile(r"\?(?:[)\]*_\"'”’]*)(?:\s|$)")
LEAD_KINDS = {"finding": "claim", "hypothesis": "claim", "objection": "objection", "question": "open_question",
              "obligation": "unfinished", "opportunity": "unfinished", "note": "claim", "decision": "claim"}
GRADE_LEAD = re.compile(r"^\W{0,6}\(?(?:formal|proved|argued|conjectured|tested|observed)\b", re.I)


def classify(block, kind, is_lead):
    """{type: how} for one prose block: how is label | section | phrase | lead | question."""
    text, found = block["text"], {}
    for t in TYPES:
        if LABELS[t].match(text):
            found[t] = "label"
        elif t in SECTIONS and not block.get("under_title") and SECTIONS[t].match(block.get("section") or ""):
            found[t] = "section"
        elif t in PHRASES and PHRASES[t].search(text):
            found[t] = "phrase"
    if QUESTION.search(text):
        found.setdefault("open_question", "question")
    if GRADE_LEAD.match(text):
        found.setdefault("claim", "label")
    if is_lead and LEAD_KINDS.get(kind):
        found.setdefault(LEAD_KINDS[kind], "lead")
    return found


def record_items(rec, body_blocks=None):
    """The record's items: one per prose block that some marker claimed, plus the count of what none did.

    Returns {items: [{line, kind, section, types: {type: how}, words, keys, text}], counts: {type: n},
    strong: {type: n} (label, section or lead only), blocks, words, prose_blocks, unmarked_blocks,
    unmarked_words, questions, headings, tail_blocks, code_blocks, declared_dependencies}."""
    bl = body_blocks if body_blocks is not None else md.blocks(rec.get("body") or "")
    kind = rec.get("kind") or ""
    items, counts, strong = [], dict.fromkeys(TYPES, 0), dict.fromkeys(TYPES, 0)
    out = {"blocks": 0, "words": 0, "prose_blocks": 0, "unmarked_blocks": 0, "unmarked_words": 0, "questions": 0,
           "headings": 0, "tail_blocks": 0, "code_blocks": 0, "source_blocks": 0}
    lead_done, prev_label = False, False
    for b in bl:
        if b["kind"] in ("title", "rule"):
            prev_label = False
            continue
        out["blocks"] += 1
        n = len(md.words(md.URL.sub(" ", b["text"])))
        out["words"] += n
        if b["kind"] == "heading":
            out["headings"] += 1
            prev_label = False
            continue
        if b["kind"] == "code":
            out["code_blocks"] += 1
            continue
        if b["tail"]:
            out["tail_blocks"] += 1
            continue
        why = residue.strong_reason(b, prev_label)
        if b["kind"] == "para":
            prev_label = bool(residue.PROV_LABEL.match(b["text"])) and b["text"].rstrip().endswith(":")
        out["prose_blocks"] += 1
        is_lead = not lead_done
        lead_done = True
        found = classify(b, kind, is_lead)
        out["questions"] += len(QUESTION.findall(b["text"]))
        if why:                         # on a source line only a label or a heading says what the line is
            found = {t: how for t, how in found.items() if how in ("label", "section")}
        if why and not found:
            out["source_blocks"] += 1
            continue
        if not found:
            out["unmarked_blocks"] += 1
            out["unmarked_words"] += n
            continue
        for t, how in found.items():
            counts[t] += 1
            if how != "phrase" and how != "question":
                strong[t] += 1
        items.append({"line": b["line"], "kind": b["kind"], "section": b["section"], "types": found, "words": n,
                      "keys": sorted(set(md.keys_in(b["text"]))), "text": b["text"]})
    fm = rec.get("frontmatter") or {}
    rel = rec.get("relations_out") if rec.get("relations_out") is not None else fm.get("relations") or []
    out["declared_dependencies"] = sum(1 for r in rel if isinstance(r, dict) and
                                       ("depends_on" in r or r.get("relation") == "depends_on"))
    out.update(items=items, counts=counts, strong=strong)
    return out


def character(rec, contents):
    """What a record without Lean mostly is, by its kind and its marked items: question, obligation, argument,
    definition, example, objection, statement, or unclassified. A reading aid, not a judgment."""
    kind, c = rec.get("kind"), contents["counts"]
    if kind in ("question",):
        return "question"
    if kind in ("obligation", "opportunity"):
        return "obligation"
    if kind == "objection":
        return "objection"
    if kind == "decision":
        return "decision"
    if c["proof"] or c["alternative_proof"]:
        return "argument"
    if c["open_question"] and contents["strong"]["open_question"] and not c["claim"]:
        return "question"
    if c["claim"]:
        return "statement"
    if c["definition"]:
        return "definition"
    if c["example"] or c["counterexample"]:
        return "example"
    return "unclassified"
