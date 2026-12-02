import SoftwareIsQuantifiable.Coverage

open SoftwareIsQuantifiable.Coverage

/-- The one roster execution of the smallest wrong case. -/
def q : Execution := ⟨7⟩

/-- A fabricated ledger: one witness record naming q's number, with
    zero boundary events. No sensor, deployment, or observation
    appears anywhere in this file, because the premise type has
    no place to put one. -/
def fabricatedLedger : List Witness := [⟨7, 0⟩]

/-- The validator chosen as the constant true function. -/
def alwaysValid : Witness → Bool := fun _ => true

/-- The corrected counterexample, inhabited at the current pin:
    the platform premise over a fabricated record. The sensor
    field at this pin is a rank comparison, filled by the
    supplied ranks 0 and 1; the append-only field is the
    trivially true proposition; mediation holds by the checker's
    own definition over the fabricated record. -/
def fabricatedPremise : PlatformPremise alwaysValid fabricatedLedger [q] where
  sensorPrivilege := 0
  observedPrivilege := 1
  sensorBelow := rfl
  ledgerAppendOnly := True
  ledgerAppendOnlyHolds := trivial
  mediated := by
    intro e he
    simp only [List.mem_singleton] at he
    subst he
    rfl

/-- The coverage theorem therefore returns its conclusion for q
    on fabricated evidence alone. -/
theorem fabricated_covers :
    ∀ e ∈ [q], recorded alwaysValid fabricatedLedger e = true :=
  coverage fabricatedPremise

/-- The same holds with any event count at all in the fabricated
    record: the count is never checked against an observation. -/
def fabricatedPremiseAnyCount (n : Nat) :
    PlatformPremise alwaysValid [⟨7, n⟩] [q] where
  sensorPrivilege := 0
  observedPrivilege := 1
  sensorBelow := rfl
  ledgerAppendOnly := True
  ledgerAppendOnlyHolds := trivial
  mediated := by
    intro e he
    simp only [List.mem_singleton] at he
    subst he
    rfl

theorem fabricated_covers_any_count (n : Nat) :
    ∀ e ∈ [q], recorded alwaysValid [⟨7, n⟩] e = true :=
  coverage (fabricatedPremiseAnyCount n)

#guard recorded alwaysValid fabricatedLedger q
#guard (missing alwaysValid fabricatedLedger [q]).isEmpty

#print axioms fabricated_covers
#print axioms fabricated_covers_any_count
