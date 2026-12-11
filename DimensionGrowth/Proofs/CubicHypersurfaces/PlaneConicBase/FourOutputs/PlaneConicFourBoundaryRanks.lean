/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourZeroEndpoints
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourOriginalSupports
import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointCriticalRanks
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports

/-! The compact ranks of the original marked pair through degrees
four to six. Compact excision pays for a single zero endpoint in
degree four and simultaneous zeroes through degree six. -/
public noncomputable section
open Module Matrix MvPolynomial Submodule
namespace DimensionGrowth.PlaneConicFour
open EllipticArtinSchreier

set_option maxHeartbeats 500000 in
/-- The original sixteen parameters support the comparison with both
nonzero endpoints, using the common boundary rank interface. -/
theorem projectedBoundaryRanks (base : EtaleData) (ι : Coeff →+* ℂ) (b : ℕ) :
    ∃ B,∀ (k : Type) [Field k] [Fintype k],ringChar k≠2 →
      ∀ (E : Endpoint k 8 4 4) (ind : LinearIndependent (Alg k) E.H)
        (e : Vec (Alg k) 4 ≃ₗ[Alg k] Vec (Alg k) 4)
        (J : Vec (Alg k) 3 →ₗ[Alg k] Vec (Alg k) 4)
        (A : Mat (Alg k) 3) (N : Matrix (Fin 4) (Fin 5) (Alg k)),
        Function.Injective Nᵀ.mulVecLin →
        (∀ x,endpointOutputValue E (e x)=N.mulVecLin (planeConicFiveValues A x)) →
        (∀ x,(e.symm x) 0=0 ↔ x∈J.range) →
        (∀ x∈E.normalOpen,(e.symm x) 0≠0) → complexity E.openSet b →
        ∃ S T : Set (Vec (Alg k) 16),complexity S B ∧ complexity T B ∧
          codimAtLeast S 2 ∧ codimAtLeast T 6 ∧
          ∀ ψ : AddChar k ℂ,boundaryRankSupport (base.withGeometricRanks ι) E ind S T ψ := by
  obtain ⟨a,support⟩ := zeroEndpointSupports
  refine ⟨16+a,?_⟩
  intro k _ _ odd E ind e J A N onto outputs marked mask size
  let K := Alg k
  let M := endpointNormalForms E ind
  obtain ⟨w,finite,zeros,rays⟩ := projectedZeroRay M e J A N onto outputs marked
  obtain ⟨A₀,A₁,c₀,c₁,d₀,d₁,one,both⟩ := support K M w
  let head := LinearMap.funLeft K K (Fin.castAdd 8 : Fin 8 → Fin (8+8))
  let L := (normalPair_twistFrame E.frame)
  let Q := head.comp L.toLinearMap
  have sur : Function.Surjective Q := (LinearMap.funLeft_surjective_of_injective K K _ (Fin.castAdd_injective 8 8)).comp L.surjective
  have off (t) (ht : t∈E.normalOpen) : t∉J.range := fun h ↦ mask t ht ((marked t).mpr h)
  refine ⟨Q ⁻¹' A₀,Q ⁻¹' A₁,complexity_linearPullback Q c₀,complexity_linearPullback Q c₁,
    codimAtLeast_surjectivePreimage Q sur d₀,codimAtLeast_surjectivePreimage Q sur d₁,?_⟩
  intro ψ y i hi h l ρ u v ω full
  let T := LinePoint.retained E.normalOpen u.2 (twoEndpointFiber M u.2 v)
  let S := LinePoint.pairedDomain M E.normalOpen u.2 v
  have inside : T⊆S := fun _ hx ↦ ⟨⟨hx.1.1,hx.1.2.2.2⟩,hx.2⟩
  have frame : Q (extendVec ρ y)=Fin.append u.2 v := by
    change head (normalPair_twistFrame E.frame (extendVec ρ y))=_
    rw [normalPair_twistFrame_apply E.frame]
    exact funext (Fin.append_left _ _)
  by_cases nonzero : (base.withGeometricRanks ι).rank (LinePoint.retainedPhase M E (Fin.append u.2 v) (Fin.append u.1 ω)) ψ 0 i≠0
  · exact Or.inl nonzero
  apply Or.inr
  have impossible (cut : 7 ≤ i ∨ (5 ≤ i ∧ ¬(u.2∈LinePoint.externalRays M J.range ∧ v=0))) : False :=
    full (Nat.eq_zero_of_le_zero ((LinePoint.originalRank_le_nonzeroEndpoints base ι E ind odd ⟨b,size⟩
      J.range finite off ψ h l i cut).trans (Nat.le_of_eq (not_not.mp nonzero))))
  by_cases joint : u.2∈K ∙ w ∧ v=0
  · refine Or.inr ⟨by by_contra! high;exact impossible (Or.inl (by omega)),?_⟩
    change Q (extendVec ρ y)∈A₁
    rw [frame,joint.2]
    exact both u.2 joint.1
  have low : i≤4 := by
    by_contra! high
    exact impossible (Or.inr ⟨high,fun h ↦ joint ⟨rays h.1,h.2⟩⟩)
  left
  refine ⟨low,?_⟩
  change Q (extendVec ρ y)∈A₀
  rw [frame]
  obtain ⟨x,hx⟩ : (S \ T).Nonempty := by
    by_contra! empty
    have same : S=T := Set.Subset.antisymm (fun x hx ↦ Classical.byContradiction (fun hy ↦
      (Set.eq_empty_iff_forall_notMem.mp empty x) ⟨hx,hy⟩)) inside
    have eq : E.reduced h l true=LinePoint.retainedPhase M E (Fin.append u.2 v) (Fin.append u.1 ω) := by
      rw [E.reduced_eq_scalarPolynomial h l true,LinePoint.reducedDomain E ind h l,
        show LinePoint.pairedDomain M E.normalOpen u.2 v=T from same,LinePoint.originalOpenPhase E ind h l]
    exact full (by rw [eq]; exact not_not.mp nonzero)
  let t := front (n:=2) x
  have rel : back x 0 • M.mapValue t+back x 1 • M.mapValue (t+u.2)= -v := hx.1.1.2
  by_cases left : M.mapValue t=0
  · have on := zeros t (off t hx.1.2.1) left
    rw [left,smul_zero,zero_add] at rel
    have freq : v=(-back x 1) • M.mapValue (t+u.2) := by
      rw [neg_smul,rel,neg_neg]
    by_cases right : M.mapValue (t+u.2)=0
    · have on₂ := zeros (t+u.2) (off _ hx.1.2.2) right
      have p : u.2∈K ∙ w := by simpa only [add_sub_cancel_left] using (K ∙ w).sub_mem on₂ on
      exact (joint ⟨p,by simpa only [right,smul_zero] using freq⟩).elim
    · rw [freq]
      exact (one u.2 t (-back x 1) on).1
  have right : M.mapValue (t+u.2)=0 := by
    by_contra right
    exact hx.2 ⟨⟨hx.1.1.1,left,right,rel⟩,hx.1.2⟩
  have on := zeros (t+u.2) (off _ hx.1.2.2) right
  rw [right,smul_zero,add_zero] at rel
  have freq : v=(-back x 0) • M.mapValue t := by rw [neg_smul,rel,neg_neg]
  rw [freq]
  simpa only [add_sub_cancel_right] using (one u.2 (t+u.2) (-back x 0) on).2

end DimensionGrowth.PlaneConicFour
