import Mathlib.Tactic.Attr.Register

/-- Simp set for evaluating Kestrel terms in this project's structure:
    unfolds the Kestrel term abbreviations and rewrites each interpreted
    function symbol to the `Logic` primitive that interprets it. -/
register_simp_attr ksimp
