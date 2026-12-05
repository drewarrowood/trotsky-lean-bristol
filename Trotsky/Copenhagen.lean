/-!
# The Copenhagen syllogism

Paraphrase only; this file does not quote the trial or the commission.

At the first Moscow trial in August 1936, the defendant E. S. Holtzman testified
that in 1932 he met Leon Sedov at the Hotel Bristol in Copenhagen and was taken
to Trotsky. The prosecution argued that such a meeting made him an agent of a
Trotskyist terrorist center.

`holtzman_is_agent` is that inference as a Barbara-style syllogism: everyone who
met Sedov at the Bristol in 1932 is an agent; Holtzman met Sedov at the Bristol
in 1932; therefore Holtzman is an agent. The premises are hypotheses. Lean
certifies the step whether or not they are true. Any falsity lives in the
hypotheses Lean is given, not in the derivation.

`prosecution_inconsistent` adds one further hypothesis, taken from the Dewey
Commission's findings published as *Not Guilty* (1938): the Hotel Bristol did
not exist in 1932, the hotel having been demolished in 1917. The commission
also found that Sedov was not in Copenhagen then. That second finding is not a
hypothesis of the theorem below.

A meeting at a place in a year is modelled as the conjunction of a meeting-claim
and the existence of the place. Existence then follows by `And.right`, with no
`axiom`. Under that modelling the prosecution's premises and the non-existence
hypothesis derive `False`.
-/

namespace Trotsky.Copenhagen

/-- Persons named in the episode. The syllogism below uses Holtzman and Sedov.
`trotsky` is named because the testimony says Holtzman was taken on to him;
no theorem here uses that further step. -/
inductive Person where
  | holtzman
  | sedov
  | trotsky
  deriving DecidableEq, Repr

/-- `bristol` is the Copenhagen hotel named in the 1936 testimony. -/
inductive Place where
  | bristol
  deriving DecidableEq, Repr

/-- A calendar year, carried as data. No chronology is asserted. -/
abbrev Year := Nat

/-- A bare claim that two people met at a place in a year, before asking
whether the place existed. Supplied per theorem, never asserted globally. -/
abbrev ClaimedMeeting := Person → Person → Place → Year → Prop

/-- Whether a place existed in a year. Supplied per theorem. -/
abbrev Existed := Place → Year → Prop

/-- A meeting at a place in a year.

This is a modelling choice: the claim that the two people met there then, and
the existence of the place that year. It is not an `axiom` and not a finding
read off the archives. Existence is a conjunct, so a meeting requires the
place to have existed (`meeting_requires_existence`). Existence alone does not
give a meeting, and a claim alone does not either. -/
def Met (claimed : ClaimedMeeting) (existed : Existed)
    (visitor whom : Person) (place : Place) (year : Year) : Prop :=
  claimed visitor whom place year ∧ existed place year

/-- From the modelling in `Met`: a meeting at a place in a year requires the
place to have existed that year. Projection, not an axiom. -/
theorem meeting_requires_existence
    {claimed : ClaimedMeeting} {existed : Existed}
    {visitor whom : Person} {place : Place} {year : Year}
    (h : Met claimed existed visitor whom place year) : existed place year :=
  h.2

/-- Barbara-style singular syllogism: every M is P; s is M; therefore s is P.
The predicates are arbitrary. Nothing here is about a hotel or a trial. -/
theorem barbara {α : Type} {M P : α → Prop} {s : α}
    (major : ∀ x, M x → P x) (minor : M s) : P s :=
  major s minor

/-- (a) The Copenhagen inference is valid in form.

Everyone who met Sedov at the Bristol in 1932 is an agent.
Holtzman met Sedov at the Bristol in 1932.
Therefore Holtzman is an agent.

`claimed`, `existed`, and `isAgent` are hypotheses. The proof does not need
them to be true. -/
theorem holtzman_is_agent
    (claimed : ClaimedMeeting) (existed : Existed) (isAgent : Person → Prop)
    (major :
      ∀ p : Person,
        Met claimed existed p Person.sedov Place.bristol 1932 → isAgent p)
    (minor : Met claimed existed Person.holtzman Person.sedov Place.bristol 1932) :
    isAgent Person.holtzman :=
  barbara major minor

/-- (b) The prosecution's premise set is inconsistent with the commission's
hypothesis that the Bristol did not exist in 1932.

The `let` records that the Barbara step still fires on these same premises:
the derivation of "Holtzman is an agent" is valid, and the premises Lean took
as hypotheses are what cannot all hold. -/
theorem prosecution_inconsistent
    (claimed : ClaimedMeeting) (existed : Existed) (isAgent : Person → Prop)
    (major :
      ∀ p : Person,
        Met claimed existed p Person.sedov Place.bristol 1932 → isAgent p)
    (minor : Met claimed existed Person.holtzman Person.sedov Place.bristol 1932)
    (bristolGone : ¬ existed Place.bristol 1932) : False :=
  let _agent : isAgent Person.holtzman := barbara major minor
  absurd (meeting_requires_existence minor) bristolGone

end Trotsky.Copenhagen
