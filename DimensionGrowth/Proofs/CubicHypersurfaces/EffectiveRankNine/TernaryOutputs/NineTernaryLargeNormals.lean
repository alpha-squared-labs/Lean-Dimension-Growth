/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.TernaryOutputs.NineTernaryUniformSlice
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.RectangularWidths
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections

/-! A normal larger than the last coordinate width costs only the
boundary term in the affine three-plane lattice estimate. All such
normals are counted at once, so no coefficient height cutoff is needed. -/

public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

theorem nineTernary_largeNormals (K : Type) [Field K] [NumberField K] :
    ∃ C>(0:ℝ),∀ (G : Poly K 9) (w : Vec ℝ 9) (σ : Equiv.Perm (Fin 9)) (Q : Fin 4 → Poly K 3),
      G.IsHomogeneous 3 → normalWeights G w → (∀ i : Fin 4,1/2<w (σ (Fin.natAdd 5 i))) →
      (∀ i,rename (fun j : Fin 3 ↦ σ (j.castAdd 6)) (Q i)=pderiv (σ (Fin.natAdd 5 i)) G) →
      ∀ U V W : ℝ,1≤U → 1≤V → 1≤W →
      CardBound {z : Vec K 3 × Vec K 2 × Vec K 4 | z.1∈integralBox K 3 U ∧ z.2.1∈integralBox K 2 V ∧
        z.2.2∈integralBox K 4 W ∧ eval (nineTernaryCoordinates σ z.1 z.2.1 z.2.2) G=0 ∧
        (fun i ↦ eval z.1 (Q i))≠0 ∧ W≤Height.mulHeight (fun i ↦ eval z.1 (Q i))}
        (C*U^3*V^2*W^2) := by
  classical
  obtain ⟨c,hc,planes⟩ := subspaceBox_height_count K 4
  let m := (3:ℝ)^finrank ℚ K
  have mp : 0<m := by dsimp [m]; positivity
  have cp := zero_lt_one.trans_le hc
  refine ⟨m^5*(2*c),by positivity,?_⟩
  intro G w σ Q hom weights high output U V W hu hv hw
  let f (x : Vec K 3) (i : Fin 4) := eval x (Q i)
  let S := {z : Vec K 3 × Vec K 2 × Vec K 4 | z.1∈integralBox K 3 U ∧ z.2.1∈integralBox K 2 V ∧
    z.2.2∈integralBox K 4 W ∧ eval (nineTernaryCoordinates σ z.1 z.2.1 z.2.2) G=0 ∧ f z.1≠0 ∧ W≤Height.mulHeight (f z.1)}
  have full (n : ℕ) (R : ℝ) (hr : 1≤R) : CardBound (integralBox K n R) (m^n*R^n) := by
    simpa [m] using supportedIntegralBox_count K (Finset.univ : Finset (Fin n)) hr
  let A := integralBox K 3 U
  let M := integralBox K 2 V
  let slice (t : A) := {z∈S | z.1=t.val}
  let part (t : A) (v : M) := {z∈slice t | z.2.1=v.val}
  have fixed (t : A) (v : M) : CardBound (part t v) (2*c*W^2) := by
    by_cases nonempty : (part t v).Nonempty
    · obtain ⟨⟨t₀,v₀,h₀⟩,⟨h₀S,ht⟩,hv₀⟩ := nonempty
      change t₀=t.val at ht
      change v₀=v.val at hv₀
      subst t₀ v₀
      obtain ⟨_,_,_,origin,nf,tall⟩ := h₀S
      let H := (dotProductEquiv K _ (f t.val)).ker
      have r := (dotProductEquiv K _ (f t.val)).finrank_ker_add_one_of_ne_zero ((dotProductEquiv K _).map_ne_zero_iff.mpr nf)
      rw [finrank_fin_fun] at r
      have rk : finrank K H=2+1 := by dsimp [H]; omega
      have pack := planes H 2 rk h₀ W hw
      have heights : W≤planeHeight H := (planeHeight_dotKernel _ nf).symm ▸ tall
      have cost : W^3/planeHeight H≤W^2 := (div_le_iff₀ (Height.mulHeight_pos _)).mpr (by
        calc W^3 = W^2*W := by ring
             _ ≤ _ := mul_le_mul_of_nonneg_left heights (sq_nonneg W))
      have box := pack.weaken (show c*(W^2+W^(2+1)/planeHeight H)≤2*c*W^2 by nlinarith [mul_nonneg cp.le (sub_nonneg.mpr cost)])
      let e (h : Vec K 4) := (t.val,v.val,h)
      have img : CardBound (e '' (translateSet H h₀ ∩ integralBox K 4 W)) (2*c*W^2) :=
        ⟨box.1.image e,(Nat.cast_le.mpr (Set.ncard_image_le box.1)).trans box.2⟩
      apply img.subset
      rintro ⟨x,y,h⟩ ⟨⟨s,ex⟩,ey⟩
      change x=t.val at ex
      change y=v.val at ey
      subst x y
      have step := nineTernaryCoordinates_difference hom weights σ high Q output t.val v.val h h₀
      have van : f t.val ⬝ᵥ (h-h₀)=0 := step.symm.trans (by
        rw [show eval (nineTernaryCoordinates σ t.val v.val h) G=0 from s.2.2.2.1,
          show eval (nineTernaryCoordinates σ t.val v.val h₀) G=0 from origin,sub_zero])
      exact ⟨h,⟨van,s.2.2.1⟩,rfl⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp nonempty]
      exact ⟨Set.finite_empty,by simp; positivity⟩
  have mid (t : A) : CardBound (slice t) (m^2*V^2*(2*c*W^2)) := cardBound_of_set_cover (full 2 V hv)
    _ (part t) (fun z h ↦ ⟨⟨z.2.1,h.1.2.1⟩,h,rfl⟩) (by positivity) (fixed t)
  have all := cardBound_of_set_cover (full 3 U hu) S slice (fun z h ↦ ⟨⟨z.1,h.1⟩,h,rfl⟩) (by positivity) mid
  exact all.weaken (by ring_nf; rfl)

end DimensionGrowth
