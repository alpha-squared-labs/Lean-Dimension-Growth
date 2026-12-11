/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicFlatFrequency

/-! Fixed scalars impose four geometric conditions on the original
eighteen physical parameters whenever the axial quadratic output is active. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem nineRankThree_conicFlat_highSupport :
    ∃ e,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],4<ringChar k →
      ∀ (F : Poly k 9),F.IsHomogeneous 3 → ∀ (M : Mat k 6),M.IsSymm → M.rank=3 →
      ∀ (B : Fin 6 → Poly k 3),(∀ i,(B i).IsHomogeneous 2) → ∀ (V : QuadricConicFrame M B) (c : Poly k 3),c.IsHomogeneous 3 →
      (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun p ↦ eval p c) x t) →
      V.axis 0=0 → quadricZeroCentreOutputs B V.axis≠0 → ∀ (ψ : AddChar k ℂ),ψ≠1 →
      ∃ S : Vec (Alg k) (9+9) → Set (Vec (Alg k) 2),complexity (joint S) e ∧ (∀ s,codimAtLeast {z | s∈S z} 4) ∧
        ∀ (z : Vec k 18) (s : Vec k 2),V.freeSweep (front (n:=3) (back (m:=9) z)) (back (m:=6) (front (n:=9) z)) →
          Fin.tail (V.coordinates (back (m:=6) (front (n:=9) z)))≠0 → ¬geomGrid (S (extendVec (algebraMap k (Alg k)) z)) s →
          ‖quadricPhysicalPair F ψ (front (n:=9) z) (back (m:=9) z) s‖≤12*residueSize k^(5:ℝ) := by
  obtain ⟨e,project⟩ := nineRankThree_conicIncidenceProjection 32
  refine ⟨e,?_⟩
  intro k _ _ _ _ large F hom M sym rk B bh V c ch model marked active ψ nt
  let K := Alg k
  let η := algebraMap k K
  let : NeZero (2:K) := ⟨by simpa only [map_ofNat] using (map_ne_zero η).mpr (NeZero.ne (2:k))⟩
  let f := M.mulVecLin
  obtain ⟨j,retract⟩ := f.range.subtype.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr f.range.injective_subtype)
  obtain ⟨r,inverse⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let J := r.comp j
  have inv (v : Vec k 6) (hv : v∈f.range) : M*ᵥJ v=v := by
    let a : f.range := ⟨v,hv⟩
    have ja : j v=a := DFunLike.congr_fun retract a
    change f (r (j v))=v
    rw [ja]
    exact congrArg Subtype.val (DFunLike.congr_fun inverse a)
  by_cases mem : quadricZeroCentreOutputs B V.axis∈f.range
  swap
  · obtain ⟨S,cs,js,_⟩ := project K ∅ ⟨by decide,[],by simp,by simp,by simp⟩
      (fun _ _ _ ↦ Or.inl (by ext;simp))
    refine ⟨S,cs,js,?_⟩
    intro z s sweep np _
    by_contra! high
    obtain ⟨ns,a,_,_,_,axis,_⟩ := nineRankThree_conicLargePair large F hom M sym rk B bh V c ch model marked (front (n:=9) z) (back (m:=9) z) s sweep np ψ nt high
    exact mem (by simpa only [smul_smul,inv_mul_cancel₀ ns,one_smul] using f.range.smul_mem (s 0+s 1)⁻¹ axis)
  let D := QuadricConicFlatData.ofFrame F V c J
  obtain ⟨cx,dim⟩ := QuadricConicFlatData.ofFrame_fibres η F hom sym rk bh V c ch J ((inv _ mem).trans_ne active)
  obtain ⟨S,cs,js,contains⟩ := project K (D.incidence η) cx dim
  refine ⟨S,cs,js,?_⟩
  intro z s sweep np off
  by_contra! high
  let h := front (m:=9) (n:=9) z
  let w := back (m:=9) (n:=9) z
  obtain ⟨a,ground⟩ := QuadricConicFlatData.ofFrame_high large F hom M sym rk B bh V c ch model marked J inv h w s sweep np ψ nt high
  have moved := D.tests_map (RingHom.id k) η s h a w
  rw [RingHom.comp_id] at moved
  have on : QuadricConicFlatData.onTests (D.tests η (η ∘ s) (η ∘ h) (η a) (η ∘ w)) := by
    rw [←moved];simpa only [QuadricConicFlatData.onTests,Function.comp_apply,map_eq_zero,map_ne_zero] using ground
  have hit := contains (η ∘ s) (η ∘ h) (η ∘ w) (![η a]) ((D.incidence_pack η _ _ _ _).mpr on)
  apply off
  change η ∘ s∈S (extendVec η z)
  have pack : Fin.append (η ∘ h) (η ∘ w)=extendVec η z := by
    funext i;cases i using Fin.addCases <;> simp [Function.comp_def,h,w,extendVec,front,back,-Fin.natAdd_eq_addNat]
  rwa [pack] at hit

end DimensionGrowth
