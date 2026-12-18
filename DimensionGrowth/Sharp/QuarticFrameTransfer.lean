/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ShortSectionCoverMoment
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ShortSectionAuxiliaryDegrees
public import DimensionGrowth.Sharp.QuarticPerFrame
public import DimensionGrowth.Sharp.LongLines
public import DimensionGrowth.Sharp.SectionReduction
import Mathlib.Tactic

/-! Transfer the chosen lines and their complement in a height-maximizing basis. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth
open SharpPlane SharpConic SharpCaps SharpQuartic


def SharpPlane.off {K : Type} [Field K] {n : ℕ} (S : Set (Point K n)) (U : Submodule K (Vec K n))
    (I : Finset (Submodule K (Vec K n))) :=
  {p ∈ S | p ∈ linearPoints U ∧ ∀ V ∈ I, p ∉ linearPoints V}

def Claim.quarticFrameTransfer : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (η E a L : ℝ),
    0 < η → 1 ≤ E → 2 ≤ a → 0 < L → ∃ C s : ℝ, 0 < C ∧ 1 ≤ s ∧
    ∀ F : Poly K n, geoForm 4 F → ∀ B ≥ (2:ℝ), ∀ S ⊆ atHeight (hypersurface F) B,
    ∀ U : Submodule K (Vec K n), finrank K U = 4 → planeHeight U ≤ E*B → ¬ SharpPencil.bad F 4 U →
    ∀ exc : Bool, (exc = false → ∀ b : Basis (Fin 4) K U,
      familyBound (linearPullback (frameEmbedding b) F) (1/2) L) →
    ∃ I : Finset (Submodule K (Vec K n)), (∀ V ∈ I, V ∈ onLines F ∧ V ≤ U) ∧
      let M := C*B^(3*η)*price (s*(B/relMinimum U 1)) (fibreHeight F U a) exc
      (I.card:ℝ) ≤ M ∧ CardBound (off S U I) M

set_option maxHeartbeats 900000 in
theorem Result.quarticFrameTransfer : Claim.quarticFrameTransfer := by
  intro K _ _ n η E a L he hE ha hL
  obtain ⟨M,hM,first⟩ := firstMinimum_pow_le_planeHeight K n
  obtain ⟨c,hc,coords⟩ := shortBasis_coordinateHeight K n 4 (by decide) a (by linarith)
  obtain ⟨A,hA,per⟩ := quarticPerFrame K η L he hL
  let s := max c (2*M*E)
  have hs : 1 ≤ s := (show 1 ≤ 2*M*E by
    nlinarith [mul_le_mul hM hE zero_le_one (zero_le_one.trans hM)]).trans (le_max_right ..)
  refine ⟨A*s^(3*η),s,by positivity,hs,?_⟩
  intro F geo B big S sub U dim height good exc family
  have bp : 0 < B := by linarith
  let μ := relMinimum U 1
  let T := s*(B/μ)
  have unit : 1 ≤ μ := relMinimum_one_le U le_rfl (by omega)
  have mup := zero_lt_one.trans_le unit
  have bound : μ ≤ M*(E*B) := by
    have minimum := first U (by omega)
    rw [dim] at minimum
    exact ((le_self_pow₀ unit (by decide : 4 ≠ 0)).trans minimum).trans
      (mul_le_mul_of_nonneg_left height (zero_le_one.trans hM))
  have high : 2 ≤ T := by
    unfold T
    rw [←mul_div_assoc,le_div_iff₀ mup]
    calc
      2*μ ≤ 2*(M*(E*B)) := by gcongr
      _ = 2*M*E*B := by ring
      _ ≤ s*B := mul_le_mul_of_nonneg_right (le_max_right ..) bp.le
  obtain ⟨z,frame,top⟩ := sectionHeight_attained F U dim ha
  obtain ⟨b,cols,pull⟩ := sectionBasis_of_columns F frame.1 frame.2.1
  let G := linearPullback (frameEmbedding b) F
  have im : (frameEmbedding b).range = U := by
    rw [frameEmbedding,LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr b.equivFun.symm.surjective),Submodule.range_subtype]
  have integral : geoForm 4 G := Classical.byContradiction fun h ↦ good ⟨4,_,im,h⟩
  obtain ⟨J,inside,num,cost⟩ := per G integral T high exc (fun h ↦ family h b)
  have eq : coeffHeight G = fibreHeight F U a := (congrArg coeffHeight pull).trans top.symm
  rw [eq] at num cost
  let w := price T (fibreHeight F U a) exc
  have pos : 0 ≤ w := by
    have ht : 0 < T := by linarith
    have hh : 0 < fibreHeight F U a := eq ▸ (show 0 < coeffHeight G from Height.mulHeight_pos _)
    unfold w SharpPlane.price
    split <;> positivity
  have pay : A*T^(3*η)*w ≤ A*s^(3*η)*B^(3*η)*w := by
    have lim : T ≤ s*B := mul_le_mul_of_nonneg_left (div_le_self bp.le unit) (zero_le_one.trans hs)
    rw [mul_assoc A (s^(3*η)) (B^(3*η)),←Real.mul_rpow (zero_le_one.trans hs) bp.le]
    gcongr
  let push (V : Submodule K (Vec K 4)) := V.map (frameEmbedding b)
  let I := J.image push
  refine ⟨I,?_,(Nat.cast_le.mpr Finset.card_image_le).trans (num.trans pay),?_⟩
  · intro V hv
    obtain ⟨W,hw,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨rk,van⟩ := inside hw
    refine ⟨⟨(Submodule.equivMapOfInjective _ (frameEmbedding_injective b) W).finrank_eq.symm.trans rk,?_⟩,?_⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact (eval_linearPullback _ _ _).symm.trans (van x hx)
    · rintro _ ⟨x,_,rfl⟩
      exact im.le (LinearMap.mem_range_self _ _)
  let X := off S U I
  let q (x : X) : linearPoints U := ⟨x.val,x.property.2.1⟩
  let f (x : X) := framePoint b (q x)
  have inj : Function.Injective f := fun _ _ h ↦
    Subtype.ext (congrArg (fun z : linearPoints U ↦ z.val) (framePoint_injective b h))
  have target : Set.range f ⊆ {p ∈ atHeight (hypersurface G) T | ∀ V ∈ J, p ∉ linearPoints V} := by
    rintro _ ⟨x,rfl⟩
    have hx := sub x.property.1
    refine ⟨⟨framePoint_mem_section b (q x) geo.1 hx.1,?_⟩,fun V hv hit ↦ ?_⟩
    · change (Projectivization.mk K _ _).mulHeight ≤ _
      rw [Projectivization.mulHeight_mk]
      have bh := coords U dim b (fun i ↦ (cols i) ▸ frame.2.2 i) x.val x.property.2.1
      exact bh.trans ((div_le_div_of_nonneg_right (mul_le_mul (le_max_left ..) hx.2
        x.val.mulHeight_pos.le (zero_le_one.trans hs)) mup.le).trans_eq (mul_div_assoc ..))
    · exact x.property.2.2 _ (Finset.mem_image_of_mem push hv) ((framePoint_mem_subspace b (q x) V).mp hit)
  have card := (cost.subset target).2
  rw [Set.ncard_range_of_injective inj,Nat.card_coe_set_eq] at card
  exact ⟨(atHeight_finite _ _).subset (fun _ hx ↦ sub hx.1),card.trans pay⟩

end DimensionGrowth
