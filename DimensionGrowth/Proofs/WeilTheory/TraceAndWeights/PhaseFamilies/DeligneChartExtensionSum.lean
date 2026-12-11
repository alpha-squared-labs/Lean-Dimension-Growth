/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DelignePhaseFrobeniusPoints

/-! Rational points and original character sums of a disjoint family of
geometric charts, for every finite extension of the coefficient field. -/
public noncomputable section
open scoped Classical
namespace DimensionGrowth.Deligne
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private def fixedFamilyEquiv {I Y : Type} {X : I → Type} (e : (Σ i, X i) ≃ Y)
    (p : ∀ i, X i → X i) (q : Y → Y)
    (comm : ∀ i x, e ⟨i,p i x⟩ = q (e ⟨i,x⟩)) :
    (Σ i, {x : X i // p i x = x}) ≃ {y : Y // q y = y} := by
  let f (v : Σ i, {x : X i // p i x = x}) : {y : Y // q y = y} :=
    ⟨e ⟨v.1,v.2.val⟩,(comm v.1 v.2.val).symm.trans (congrArg (fun x ↦ e ⟨v.1,x⟩) v.2.property)⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨i,x,hx⟩ ⟨j,y,hy⟩ h
    obtain ⟨rfl,h⟩ := Sigma.mk.inj_iff.mp (e.injective (congrArg Subtype.val h))
    cases eq_of_heq h
    rfl
  · intro y
    obtain ⟨⟨i,x⟩,eq⟩ := e.surjective y.val
    have h : p i x = x := sigma_mk_injective (e.injective ((comm i x).trans
      ((congrArg q eq).trans (y.property.trans eq.symm))))
    exact ⟨⟨i,x,h⟩,Subtype.ext eq⟩

variable {k E : Type} [Field k] [Field E] [Fintype E] [Algebra k E]
    {m n : ℕ} {I : Type} {d : I → ℕ} (j : E →ₐ[k] Alg k) (z : Vec E m)
    (A : Phase k m n) (desc : A.definedOver) (B : ∀ i, Phase k m (d i))
    (defined : ∀ i, (B i).definedOver)
local notation "t" => extendVec j.toRingHom z
local notation "geo" A:arg => ↥(Phase.domain A (t))
local notation "rat" A:arg => {x // extendVec j.toRingHom x ∈ Phase.domain A (t)}

/-- A coordinate projection which is a bijection on the disjoint union of
geometric charts is a bijection on points of the specified finite field. -/
def chartFamilyRationalEquiv (e : (Σ i, geo (B i)) ≃ geo A)
    (pick : ∀ i, Fin n → Fin (d i))
    (coord : ∀ i (x : geo (B i)) h, (e ⟨i,x⟩).val h = x.val (pick i h)) :
    (Σ i, rat (B i)) ≃ rat A := by
  let p i := phaseFibrePermutation j (B i) (defined i) z
  let q := phaseFibrePermutation j A desc z
  have comm (i) (x : geo (B i)) : e ⟨i,p i x⟩ = q (e ⟨i,x⟩) := by
    apply Subtype.ext
    funext h
    rw [coord,phaseFibrePermutation_apply]
    exact congrArg (phaseFieldFrobenius j) (coord i x h).symm
  exact (Equiv.sigmaCongrRight (fun i ↦ (phaseFibreFixedEquiv j (B i) (defined i) z).symm)).trans
    ((fixedFamilyEquiv e (fun i ↦ p i) q comm).trans (phaseFibreFixedEquiv j A desc z))

theorem chartFamilyRationalEquiv_geometric (e : (Σ i, geo (B i)) ≃ geo A)
    (pick : ∀ i, Fin n → Fin (d i))
    (coord : ∀ i (x : geo (B i)) h, (e ⟨i,x⟩).val h = x.val (pick i h))
    (v : Σ i, rat (B i)) :
    extendVec j.toRingHom ((chartFamilyRationalEquiv j z A desc B defined e pick coord) v).val =
      (e ⟨v.1,⟨_,v.2.property⟩⟩).val := by
  let a := chartFamilyRationalEquiv j z A desc B defined e pick coord v
  have h := phaseFibreFixedEquiv_symm_val j A desc z a
  rw [← h]
  change (((phaseFibreFixedEquiv j A desc z).symm ((phaseFibreFixedEquiv j A desc z) _)).val).val = _
  rw [Equiv.symm_apply_apply]
  rfl

private def rationalPhaseTerm [FiniteDimensional k E] {h : ℕ} (P : Phase k m h) (ψ : AddChar k ℂ)
    (x : Vec E h) : ℂ :=
  (quadraticChar E (geometricValue j (P.unit (t) (extendVec j.toRingHom x))) : ℂ) *
    extendChar (E := E) ψ (geometricValue j (P.value (t) (extendVec j.toRingHom x)))

private theorem sum_rationalPhaseTerm [FiniteDimensional k E] {h : ℕ} (P : Phase k m h) (ψ : AddChar k ℂ) :
    extensionSum P j ψ z = ∑ x : rat P, rationalPhaseTerm j z P ψ x.val := by
  classical
  unfold extensionSum
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

include desc defined in
/-- The original quadratic and additive character factors are preserved
point by point. The geometric fibres themselves can be infinite. -/
theorem extensionSum_eq_chartFamily [Fintype I] [FiniteDimensional k E] (ψ : AddChar k ℂ)
    (e : (Σ i, geo (B i)) ≃ geo A) (pick : ∀ i, Fin n → Fin (d i))
    (coord : ∀ i (x : geo (B i)) h, (e ⟨i,x⟩).val h = x.val (pick i h))
    (values : ∀ i (x : geo (B i)), (B i).value (t) x.val = A.value (t) (e ⟨i,x⟩).val ∧
      (B i).unit (t) x.val = A.unit (t) (e ⟨i,x⟩).val) :
    extensionSum A j ψ z = ∑ i, extensionSum (B i) j ψ z := by
  classical
  simp only [sum_rationalPhaseTerm]
  rw [← Fintype.sum_sigma (fun v : Σ i, rat (B i) ↦ rationalPhaseTerm j z (B v.1) ψ v.2.val)]
  symm
  apply Fintype.sum_equiv (chartFamilyRationalEquiv j z A desc B defined e pick coord)
  intro v
  obtain ⟨hv,hu⟩ := values v.1 ⟨_,v.2.property⟩
  simp only [rationalPhaseTerm,chartFamilyRationalEquiv_geometric,hv,hu]

end DimensionGrowth.Deligne
