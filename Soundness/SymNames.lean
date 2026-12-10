import Mathlib.Basic.Denumerable
import Mathlib.Logic.Equiv.List
import Batteries.Data.Char.Basic

/-!
# Symbol names as ACL2 strings

An ACL2 string is a list of character codes 0–255 (`Atom.string`,
docs/BUGS.md BUG-028). The model's symbol, keyword and package names are
still Lean `String`s (BUG-033), and there are more of those: a Lean `String`
may hold code points above 255. `SYMBOL-NAME` must return an ACL2 string for
EVERY symbol value, and `INTERN-IN-PACKAGE-OF-SYMBOL` must invert it on
EVERY ACL2 string, so an interpretation of the symbol/package primitives
needs a bijection between the two.

`nameBytes : String → List UInt8` and `nameStr : List UInt8 → String` are
one:

* on ASCII they are the obvious maps (`bytes`, `dec`: one byte per
  character) — `nameBytes_ascii`, `nameStr_ascii`;
* the non-ASCII strings and the non-ASCII byte lists are both countably
  infinite, and are matched by SOME bijection (`wild`, chosen by
  `Classical.choice`). Nothing is known about it beyond bijectivity.

The code-point reading cannot be kept on all Latin-1 strings: it already
maps them ONTO the byte lists, which would leave no ACL2 string for a name
with a code point above 255. The project's reader refuses non-ASCII symbol
tokens (BUG-033), so every name it produces is read as its own bytes.

This is a device of the interpretation in `Soundness/SymAxioms.lean`, not
part of the model.
-/

namespace ACL2.Soundness
namespace SymInterp

/-- A byte list as a Lean string (bytes read as code points). -/
def dec (bs : List UInt8) : String := String.ofList (bs.map fun c => Char.ofNat c.toNat)

/-- A Lean string as a byte list (code points truncated; exact below 256). -/
def bytes (s : String) : List UInt8 := s.toList.map Char.toUInt8

/-- Every character is ASCII. (A `Bool` test, so that it is decided by
    kernel evaluation on literals.) -/
def AsciiS (s : String) : Prop := s.toList.all (fun c => decide (c.toNat < 128)) = true

/-- Every byte is ASCII. -/
def AsciiB (b : List UInt8) : Prop := b.all (fun c => decide (c.toNat < 128)) = true

instance (s : String) : Decidable (AsciiS s) :=
  inferInstanceAs (Decidable (_ = true))
instance (b : List UInt8) : Decidable (AsciiB b) :=
  inferInstanceAs (Decidable (_ = true))

theorem AsciiS.lt {s : String} (h : AsciiS s) {c : Char} (hc : c ∈ s.toList) : c.toNat < 128 := by
  simpa using List.all_eq_true.1 h c hc

theorem AsciiB.lt {b : List UInt8} (h : AsciiB b) {c : UInt8} (hc : c ∈ b) : c.toNat < 128 := by
  simpa using List.all_eq_true.1 h c hc

theorem asciiS_iff {s : String} : AsciiS s ↔ ∀ c ∈ s.toList, c.toNat < 128 := by
  simp [AsciiS]

theorem asciiB_iff {b : List UInt8} : AsciiB b ↔ ∀ c ∈ b, c.toNat < 128 := by
  simp [AsciiB]

theorem char_roundtrip (c : Char) (h : c.toNat < 256) : Char.ofNat c.toUInt8.toNat = c := by
  have : c.toUInt8.toNat = c.toNat := by
    simp only [Char.toUInt8, Char.toNat] at h ⊢
    simp only [UInt32.toNat_toUInt8]
    omega
  rw [this, Char.ofNat_toNat]

theorem toNat_ofNat_byte (b : UInt8) : (Char.ofNat b.toNat).toNat = b.toNat := by
  have h : b.toNat < 256 := b.toNat_lt
  have hv : b.toNat.isValidChar := Or.inl (by omega)
  simp [Char.toNat_ofNat, hv]

theorem byte_roundtrip (b : UInt8) : (Char.ofNat b.toNat).toUInt8 = b := by
  have h : b.toNat < 256 := b.toNat_lt
  apply UInt8.toNat_inj.1
  have hv := toNat_ofNat_byte b
  simp only [Char.toUInt8, Char.toNat] at hv ⊢
  simp only [UInt32.toNat_toUInt8, hv]
  omega

theorem dec_bytes {s : String} (h : AsciiS s) : dec (bytes s) = s := by
  have : ((s.toList.map Char.toUInt8).map fun c => Char.ofNat c.toNat) = s.toList := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id s.toList]
    apply List.map_congr_left
    intro c hc
    exact char_roundtrip c (by have := h.lt hc; omega)
  rw [dec, bytes, this, String.ofList_toList]

theorem bytes_dec (b : List UInt8) : bytes (dec b) = b := by
  simp only [bytes, dec, String.toList_ofList, List.map_map]
  conv_rhs => rw [← List.map_id b]
  apply List.map_congr_left
  intro c _
  exact byte_roundtrip c

theorem asciiB_bytes {s : String} (h : AsciiS s) : AsciiB (bytes s) := by
  rw [asciiB_iff]
  intro b hb
  simp only [bytes, List.mem_map] at hb
  obtain ⟨c, hc, rfl⟩ := hb
  have := h.lt hc
  simp only [Char.toUInt8, Char.toNat, UInt32.toNat_toUInt8] at this ⊢
  omega

theorem asciiS_dec {b : List UInt8} (h : AsciiB b) : AsciiS (dec b) := by
  rw [asciiS_iff]
  intro c hc
  simp only [dec, String.toList_ofList, List.mem_map] at hc
  obtain ⟨x, hx, rfl⟩ := hc
  have := h.lt hx
  rw [toNat_ofNat_byte]
  exact this

instance : Countable Char := Function.Injective.countable (f := Char.toNat) fun a b h => by
  rw [← Char.ofNat_toNat a, ← Char.ofNat_toNat b, h]

instance : Countable UInt8 := Function.Injective.countable (f := UInt8.toNat) fun _ _ h =>
  UInt8.toNat_inj.1 h

instance : Countable String := Function.Injective.countable (f := String.toList) fun a b h => by
  rw [← String.ofList_toList (s := a), ← String.ofList_toList (s := b), h]

/-- A character that is not ASCII. -/
def wideChar : Char := Char.ofNat 233

theorem not_asciiS_wide (n : Nat) : ¬ AsciiS (String.ofList (List.replicate (n + 1) wideChar)) := by
  intro h
  have := h.lt (c := wideChar) (by simp)
  revert this
  decide

theorem not_asciiB_wide (n : Nat) : ¬ AsciiB (List.replicate (n + 1) (233 : UInt8)) := by
  intro h
  have := h.lt (c := 233) (by simp)
  revert this
  decide

instance : Infinite {s : String // ¬ AsciiS s} :=
  Infinite.of_injective (fun n : Nat => ⟨_, not_asciiS_wide n⟩) fun a b h => by
    have := congrArg (fun s : {s : String // ¬ AsciiS s} => s.1.toList.length) h
    simpa using this

instance : Infinite {b : List UInt8 // ¬ AsciiB b} :=
  Infinite.of_injective (fun n : Nat => ⟨_, not_asciiB_wide n⟩) fun a b h => by
    have := congrArg (fun s : {b : List UInt8 // ¬ AsciiB b} => s.1.length) h
    simpa using this

/-- Some bijection between the non-ASCII Lean strings and the non-ASCII byte
    lists (both countably infinite). Nothing depends on which one. -/
noncomputable def wild : {s : String // ¬ AsciiS s} ≃ {b : List UInt8 // ¬ AsciiB b} :=
  Classical.choice nonempty_equiv_of_countable

/-- The ACL2 string a Lean-`String` name stands for. -/
noncomputable def nameBytes (s : String) : List UInt8 :=
  if h : AsciiS s then bytes s else (wild ⟨s, h⟩).1

/-- The Lean-`String` name an ACL2 string is carried by. -/
noncomputable def nameStr (b : List UInt8) : String :=
  if h : AsciiB b then dec b else (wild.symm ⟨b, h⟩).1

theorem nameBytes_ascii {s : String} (h : AsciiS s) : nameBytes s = bytes s := by
  simp [nameBytes, h]

theorem nameStr_ascii {b : List UInt8} (h : AsciiB b) : nameStr b = dec b := by
  simp [nameStr, h]

theorem nameStr_nameBytes (s : String) : nameStr (nameBytes s) = s := by
  by_cases h : AsciiS s
  · rw [nameBytes_ascii h, nameStr_ascii (asciiB_bytes h), dec_bytes h]
  · have hb : ¬ AsciiB (nameBytes s) := by
      simp only [nameBytes, h, dite_false]; exact (wild ⟨s, h⟩).2
    simp only [nameStr, hb, dite_false]
    simp [nameBytes, h]

theorem nameBytes_nameStr (b : List UInt8) : nameBytes (nameStr b) = b := by
  by_cases h : AsciiB b
  · rw [nameStr_ascii h, nameBytes_ascii (asciiS_dec h), bytes_dec]
  · have hs : ¬ AsciiS (nameStr b) := by
      simp only [nameStr, h, dite_false]; exact (wild.symm ⟨b, h⟩).2
    simp only [nameBytes, hs, dite_false]
    simp [nameStr, h]

theorem nameBytes_inj {a b : String} (h : nameBytes a = nameBytes b) : a = b := by
  rw [← nameStr_nameBytes a, h, nameStr_nameBytes]

theorem nameStr_inj {a b : List UInt8} (h : nameStr a = nameStr b) : a = b := by
  rw [← nameBytes_nameStr a, h, nameBytes_nameStr]

/-- The name of an ASCII string literal is its bytes. -/
theorem nameBytes_lit (s : String) (h : AsciiS s := by decide +kernel) : nameBytes s = bytes s :=
  nameBytes_ascii h

/-- The bytes of an ASCII string literal name that literal. -/
theorem nameStr_lit (s : String) (h : AsciiS s := by decide +kernel) : nameStr (bytes s) = s := by
  rw [nameStr_ascii (asciiB_bytes h), dec_bytes h]

@[simp] theorem nameBytes_eq_iff {a b : String} : nameBytes a = nameBytes b ↔ a = b :=
  ⟨nameBytes_inj, fun h => h ▸ rfl⟩

@[simp] theorem nameStr_eq_iff {a b : List UInt8} : nameStr a = nameStr b ↔ a = b :=
  ⟨nameStr_inj, fun h => h ▸ rfl⟩

theorem nameBytes_empty : nameBytes "" = [] := nameBytes_lit ""

theorem nameStr_nil : nameStr [] = "" := nameStr_lit ""

theorem nameStr_eq_empty {b : List UInt8} : nameStr b = "" ↔ b = [] := by
  rw [← nameStr_nil, nameStr_eq_iff]

theorem nameBytes_eq_nil {s : String} : nameBytes s = [] ↔ s = "" := by
  rw [← nameBytes_empty, nameBytes_eq_iff]

/-- `nameBytes s = b` exactly when `b` names `s`. -/
theorem nameBytes_eq_comm {s : String} {b : List UInt8} : nameBytes s = b ↔ s = nameStr b :=
  ⟨fun h => by rw [← h, nameStr_nameBytes], fun h => by rw [h, nameBytes_nameStr]⟩

end SymInterp
end ACL2.Soundness
