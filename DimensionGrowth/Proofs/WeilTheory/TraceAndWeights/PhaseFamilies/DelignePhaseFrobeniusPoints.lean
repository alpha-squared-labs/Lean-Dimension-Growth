/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.FiniteField
public import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-! Frobenius orbits in the geometric fibre of the phase in WEIL2.
The fixed points are indexed by precisely the vectors used by extensionSum. -/

public noncomputable section
namespace DimensionGrowth.Deligne
variable {k E : Type} [Field k] [Field E] [Fintype E] [Algebra k E] (j : E →ₐ[k] Alg k)
/-- Arithmetic Frobenius for the actual embedded extension field. -/
@[expose] def phaseFieldFrobenius : Alg k ≃ₐ[k] Alg k := by
  letI : Algebra E (Alg k) := j.toRingHom.toAlgebra
  letI : IsScalarTower k E (Alg k) := IsScalarTower.of_algebraMap_eq fun t ↦ (j.commutes t).symm
  letI : Algebra.IsAlgebraic E (Alg k) := Algebra.IsAlgebraic.tower_top (K := k) E
  exact (FiniteField.frobeniusAlgEquivOfAlgebraic E (Alg k)).restrictScalars k

theorem phaseFieldFrobenius_apply (x : Alg k) : phaseFieldFrobenius j x = x^(Fintype.card E) := rfl

theorem phaseFieldFrobenius_fixed_iff (x : Alg k) : phaseFieldFrobenius j x = x ↔ x ∈ Set.range j := by
  let : Algebra E (Alg k) := j.toRingHom.toAlgebra
  rw [phaseFieldFrobenius_apply]
  exact TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap (K := E) x

theorem phaseFieldFrobenius_extendVec {m : ℕ} (z : Vec E m) :
    extendVec (phaseFieldFrobenius j).toRingHom (extendVec j.toRingHom z) = extendVec j.toRingHom z :=
  funext fun i ↦ (phaseFieldFrobenius_fixed_iff j _).mpr ⟨z i,rfl⟩

variable {m n : ℕ} (A : Phase k m n) (desc : A.definedOver) (z : Vec E m)
local notation "t" => extendVec j.toRingHom z
local notation "S" => A.domain (t)
local notation "φ" => phaseFieldFrobenius j

include desc in
/-- Frobenius permutes the given geometric fibre, including non-rational points. -/
@[expose] def phaseFibrePermutation : Equiv.Perm (↥(S)) := by
  let e : Vec (Alg k) n ≃ Vec (Alg k) n := Equiv.piCongrRight fun _ ↦ (φ).toEquiv
  apply e.subtypeEquiv (p := fun x ↦ x ∈ (S)) (q := fun x ↦ x ∈ (S))
  intro x
  exact (phaseFieldFrobenius_extendVec j z ▸ (desc (φ) (t) x).1).symm

theorem phaseFibrePermutation_apply (x : ↥(S)) :
    (phaseFibrePermutation j A desc z x).val = extendVec (φ).toRingHom x.val := rfl

/-- Identify the fixed locus, with its actual vector coordinates, with
the extension-field points satisfying the original phase-domain test. -/
@[expose] def phaseFibreFixedEquiv :
    {x : ↥(S) // phaseFibrePermutation j A desc z x = x} ≃
      {y : Vec E n // extendVec j.toRingHom y ∈ (S)} := by
  let f (y : {y : Vec E n // extendVec j.toRingHom y ∈ (S)}) : {x : ↥(S) // phaseFibrePermutation j A desc z x = x} :=
    ⟨⟨_,y.property⟩,Subtype.ext (phaseFieldFrobenius_extendVec j y.val)⟩
  apply Equiv.symm (Equiv.ofBijective f ?_)
  constructor
  · intro y y' eq
    exact Subtype.ext (funext fun i ↦ j.injective (congrArg (fun x ↦ x.val.val i) eq))
  · intro ⟨x,hx⟩
    have each (i : Fin n) : x.val i ∈ Set.range j :=
      (phaseFieldFrobenius_fixed_iff j _).mp (congrArg (fun u : ↥(S) ↦ u.val i) hx)
    choose y hy using each
    have eq : extendVec j.toRingHom y = x.val := funext hy
    exact ⟨⟨y,eq ▸ x.property⟩,Subtype.ext (Subtype.ext eq)⟩

theorem phaseFibreFixedEquiv_symm_val (y : {y : Vec E n // extendVec j.toRingHom y ∈ (S)}) :
    ((phaseFibreFixedEquiv j A desc z).symm y).val.val = extendVec j.toRingHom y.val := rfl

theorem phaseFibrePermutation_values (x : ↥(S)) :
    A.value (t) (phaseFibrePermutation j A desc z x).val = (φ) (A.value (t) x.val) ∧
    A.unit (t) (phaseFibrePermutation j A desc z x).val = (φ) (A.unit (t) x.val) := by
  simpa only [phaseFibrePermutation_apply,phaseFieldFrobenius_extendVec] using (desc (φ) (t) x.val).2 x.property

include desc in
/-- The phase and quadratic unit at an extension-field point are in the
image of its given embedding, so the inverse used in the sum recovers both. -/
theorem phaseFibre_values_descend (y : Vec E n) (inFibre : extendVec j.toRingHom y ∈ (S)) :
    let x := extendVec j.toRingHom y
    j (geometricValue j (A.value (t) x)) = A.value (t) x ∧ j (geometricValue j (A.unit (t) x)) = A.unit (t) x := by
  let x := extendVec j.toRingHom y
  have e := (desc (φ) (t) x).2 inFibre
  rw [phaseFieldFrobenius_extendVec j z,show extendVec (φ).toRingHom x = x from phaseFieldFrobenius_extendVec j y] at e
  exact ⟨Function.invFun_eq ((phaseFieldFrobenius_fixed_iff j _).mp e.1.symm),
    Function.invFun_eq ((phaseFieldFrobenius_fixed_iff j _).mp e.2.symm)⟩

end DimensionGrowth.Deligne
