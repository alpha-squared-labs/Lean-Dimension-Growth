/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.FourHeavyDisplacements
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryQuotientCount
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.LinearPointHeights
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum

/-! Count short original displacements against their ternary quotient
conics. The reciprocal height in the displacement count cancels the
height in the count of quotient vectors on each conic. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

theorem countTaggedFibres {α β γ : Type} {m : ℕ} {S : Set α} (q : α → β)
    {H : Set γ} (Y : γ → Set β) {U V : ℝ} (num : CardBound H U) (vp : 0 ≤ V)
    (on : ∀ h ∈ H, CardBound (Y h) V)
    (tags : ∀ b : q '' S, ∃ (t : α → Fin m) (f : α → γ), Function.Injective (fun x ↦ (t x,f x)) ∧
      ∀ x ∈ S, q x = b.val → f x ∈ H ∧ b.val ∈ Y (f x)) : CardBound S ((m:ℝ)*(U*V)) := by
  classical
  let I : Set (γ × β) := {z | z.1 ∈ H ∧ z.2 ∈ Y z.1}
  have inc := cardBound_of_set_cover num I (fun h ↦ Prod.mk h.val '' Y h.val) (fun z hz ↦
    ⟨⟨z.1,hz.1⟩,z.2,hz.2,rfl⟩) vp (fun h ↦
      ⟨(on h.val h.property).1.image _,(Nat.cast_le.mpr (Set.ncard_image_le (on h.val h.property).1)).trans (on h.val h.property).2⟩)
  choose t f inj fit using tags
  let key (x : S) : q '' S := ⟨q x, x,x.property,rfl⟩
  let encode (x : S) := (t (key x) x,(f (key x) x,q x))
  let target := (Set.univ : Set (Fin m)) ×ˢ I
  have finite : target.Finite := Set.finite_univ.prod inc.1
  have into : Set.MapsTo encode Set.univ target := fun x _ ↦ ⟨Set.mem_univ _,fit (key x) x x.property rfl⟩
  have unique : Function.Injective encode := by
    intro x y eq
    have base : key x = key y := Subtype.ext (congrArg (fun z ↦ z.2.2) eq)
    have tag : t (key x) x = t (key y) y := congrArg Prod.fst eq
    have dir : f (key x) x = f (key y) y := congrArg (fun z ↦ z.2.1) eq
    rw [base] at tag dir
    exact Subtype.ext (inj (key y) (Prod.ext tag dir))
  have source := Set.Finite.of_injOn into unique.injOn finite
  have le := (Nat.cast_le (α := ℝ)).mpr (Set.ncard_le_ncard_of_injOn _ into unique.injOn finite)
  rw [Set.ncard_univ,Nat.card_coe_set_eq] at le
  simp only [target,Set.ncard_prod,Set.ncard_univ,Nat.card_fin,Nat.cast_mul] at le
  exact ⟨Set.finite_univ_iff.mp source,le.trans (mul_le_mul_of_nonneg_left inc.2 (Nat.cast_nonneg _))⟩

theorem fourHeavy_regularFibreCount (rect : Claim.rectangularCone) (K : Type) [Field K] [NumberField K]
    (H η : ℝ) (hH : 1 ≤ H) (hη : 0 < η) :
    ∃ C > (0:ℝ), ∀ (G : Poly K 7) (w : Vec ℝ 7) (L : Vec K 9 →ₗ[K] Vec K 7)
      (σ : Equiv.Perm (Fin 7)) (X : Set (Vec K 9)) (R : ℝ),
      G.IsHomogeneous 3 → normalWeights G w → Function.Surjective L →
      (∀ i : Fin 4, 1/2 < w (σ (Fin.natAdd 3 i))) → 2 ≤ R → X ⊆ integralBox K 9 R →
      planeHeight (LinearMap.ker (fourHeavyBaseMap L σ)) ≤ H*R →
      CardBound {p ∈ X | sortedFibreIsKernel (m := 3) (h := 4) G (L '' X) (L p) σ ∧
        fourHeavyRegularDifference G (L '' X) (L p) σ} (C*R^(7+η)) := by
  classical
  obtain ⟨D,hD,directions⟩ := fourHeavy_shortDisplacements K
  obtain ⟨a,ha,bounds⟩ := subspaceBox_height_count K 9
  obtain ⟨b,hb,conic⟩ := ternaryQuotient_conicCount rect K 9 H η hH hη
  let C := 4*a*b*(D^5*H+D^6)
  have dp := zero_lt_one.trans_le hD
  have ap := zero_lt_one.trans_le ha
  have hp := zero_lt_one.trans_le hH
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro G w L σ X R hom weights sur heavy hR box height
  let Z := fourHeavyBaseMap L σ
  let Q := (fourHeavyQuadrics G σ).comp (fourHeavyTopMap L σ)
  let J := planeHeight (LinearMap.ker Z)
  let Hs := {h ∈ translateSet (LinearMap.ker Z) 0 ∩ integralBox K 9 (D*R) | geoForm 2 (Q h)}
  let S := {p ∈ X | sortedFibreIsKernel (m := 3) (h := 4) G (L '' X) (L p) σ ∧ fourHeavyRegularDifference G (L '' X) (L p) σ}
  let Y (h : Vec K 9) := {y ∈ Z '' integralBox K 9 R | eval y (Q h) = 0}
  have onto := fourHeavyBaseMap_surjective sur σ
  have dim := Z.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  have ru : 1 ≤ R := by linarith
  have rp := zero_lt_one.trans_le ru
  have jp : 0 < J := Height.mulHeight_pos _
  have num := (bounds (LinearMap.ker Z) 5 (by omega) 0 (D*R) (one_le_mul_of_one_le_of_one_le hD ru)).subset
    (S := Hs) (fun _ hx ↦ hx.1)
  have count := countTaggedFibres (m := 4) (S := S) Z Y num (show 0 ≤ b*R^(1+η)*J by positivity)
    (fun h hh ↦ conic Z onto R hR height (Q h) hh.2) (by
      rintro ⟨_,p,hpS,rfl⟩
      obtain ⟨t,f,inj,fit⟩ := directions G w L σ X p R hom weights heavy ru box hpS.1 hpS.2.1 hpS.2.2
      refine ⟨t,f,inj,?_⟩
      intro x hx same
      obtain ⟨ker,inBox,reg,on⟩ := fit x hx.1 same
      exact ⟨⟨⟨by simpa only [translateSet,Set.mem_ofPred_eq,sub_zero,LinearMap.mem_ker] using ker,inBox⟩,reg⟩,
        ⟨⟨p,box hpS.1,rfl⟩,on⟩⟩)
  apply count.weaken
  change 4*(a*((D*R)^5+(D*R)^6/J)*(b*R^(1+η)*J)) ≤ C*R^(7+η)
  rw [Real.rpow_add rp,Real.rpow_add rp,Real.rpow_one,Real.rpow_ofNat]
  calc
    _ = 4*a*b*(D^5*R^6*J + D^6*R^7)*R^η := by field_simp
    _ ≤ 4*a*b*(D^5*R^6*(H*R) + D^6*R^7)*R^η := by gcongr
    _ = _ := by dsimp only [C]; ring

end DimensionGrowth
