/- SPDX-License-Identifier: Apache-2.0
-/
module
public import FieldExtensionFiniteDimension
public import QuaternionicClassIConstructor

/-! The actual table sets of class (I), for Hilbert spaces in any Lean universe. These are
existential models, not assumed realization theorems. The finite quaternionic
set uses the literal ordinary right scalar action's opposite module.
FieldExtensionFiniteDimension supplies that module definition; this
file introduces no cyclic representation (GNS) or field-equality proof and no circular import. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
universe u
namespace AlbertSequential

/-- ALL word probabilities for one finite labelled set of tests and one fixed actual
Hilbert model, with arbitrary positive normalized real-linear state on self-adjoint operators. -/
def hilbertProjectiveTables (𝕜 : Type) [RCLike 𝕜] (n : ℕ) :
    Set (Word (Fin n) → ℝ) := {f |
  ∃ H : Type u, ∃ hN : NormedAddCommGroup H,
    letI := hN
    ∃ hI : InnerProductSpace 𝕜 H,
    letI := hI
    ∃ hC : CompleteSpace H,
    letI := hC
    ∃ M : HilbertProjectiveData (Fin n) 𝕜 H,
      ∀ w, M.toAlgebraic.probability w = f w}

/-- Finite source-field dimension; no preset dimension bound or
normal/faithful state restriction is imposed. -/
def finiteHilbertProjectiveTables (𝕜 : Type) [RCLike 𝕜] (n : ℕ) :
    Set (Word (Fin n) → ℝ) := {f |
  ∃ H : Type u, ∃ hN : NormedAddCommGroup H,
    letI := hN
    ∃ hI : InnerProductSpace 𝕜 H,
    letI := hI
    ∃ hC : CompleteSpace H,
    letI := hC
    FiniteDimensional 𝕜 H ∧
      ∃ M : HilbertProjectiveData (Fin n) 𝕜 H,
        ∀ w, M.toAlgebraic.probability w = f w}

/-- The Hilbert space has an ACTUAL ordinary right-quaternionic structure. The commutant
correspondence identifies its state on all bounded right-linear self-adjoint operators and the
chronological probabilities exactly. -/
def quaternionicProjectiveTables (n : ℕ) : Set (Word (Fin n) → ℝ) := {f |
  ∃ H : Type u, ∃ hN : NormedAddCommGroup H,
    letI := hN
    ∃ hI : InnerProductSpace ℝ H,
    letI := hI
    ∃ hC : CompleteSpace H,
    letI := hC
    ∃ S : RightQuaternionicHilbertStructure H,
      ∃ M : QuaternionicProjectiveData (Fin n) S.toOperatorStructure,
        ∀ w, M.toAlgebraic.probability w = f w}

/-- Finite dimension over the literal opposite quaternion module associated
to the ordinary RIGHT action, rather than an unrelated real-dimension premise. -/
def finiteQuaternionicProjectiveTables (n : ℕ) : Set (Word (Fin n) → ℝ) := {f |
  ∃ H : Type u, ∃ hN : NormedAddCommGroup H,
    letI := hN
    ∃ hI : InnerProductSpace ℝ H,
    letI := hI
    ∃ hC : CompleteSpace H,
    letI := hC
    ∃ S : RightQuaternionicHilbertStructure H,
      (letI := S.oppositeModule
       FiniteDimensional (Quaternion ℝ)ᵐᵒᵖ H) ∧
        ∃ M : QuaternionicProjectiveData (Fin n) S.toOperatorStructure,
          ∀ w, M.toAlgebraic.probability w = f w}

end AlbertSequential
