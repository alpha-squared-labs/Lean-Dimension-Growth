/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimensionTwoDoubleFactor
import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.SharedRootCubeHeight
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputResidualPolars
import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.ResidualConicLines
import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm

/-! The repeated factor in the descended hyperplane of the count in singular codimension two.
The two factor estimates use the original relative Plücker heights. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- In the mixed case the derivative along the span is a square on H.
In the pure case the restriction to H is the cube of its equation for S. -/
theorem doubleSection_factorHeights (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ (F : Poly K n) (S H : Submodule K (Vec K n)),
      F.IsHomogeneous 3 → S ≤ H → finrank K H+1=n → finrank K S+1=finrank K H →
      (∀ s∈S, ∀ x∈H, eval s (polar F x)=0) → (∃ x∈H, eval x F≠0) →
      (invariantSection F H S ∧ planeHeight S^3 ≤ C*coeffHeight F*planeHeight H^3) ∨
      ∃ E : Submodule K (Vec K n), invariantSection F H E ∧ finrank K E+1=finrank K S ∧
        planeHeight E*planeHeight S ≤ C*coeffHeight F*planeHeight H^2 := by
  obtain ⟨c,hc,pure⟩ := relativeCube_height K n 1
  obtain ⟨d,_,mixed⟩ := squarePolarFlag_height K n 2 1
  refine ⟨max c d,hc.trans (le_max_left ..),?_⟩
  intro F S H hom sub dim width tangent nz
  obtain ⟨p,z,ph,zp,ker⟩ := relativeHyperplane_equation sub width
  have zS {s : Vec K n} (hs : s∈S) : z s=0 := (show s∈H ⊓ z.ker from ker ▸ hs).2
  obtain ⟨U,linear,values⟩ := cubic_sectionDoubleFactor hom H z p ph zp
    (fun s hs x hx ↦ tangent s (ker ▸ hs) x hx)
  obtain ⟨a,eq⟩ := homogeneous_one linear
  let u := dotProductEquiv K (Fin n) a
  have formula (x : Vec K n) (hx : x∈H) : eval x F=(z x)^2*u x := by
    rw [values x hx,eq]
    simp [u,linForm,dotProduct]
  have base : finrank K (coordinateAnnihilator H)=1 := by
    have := coordinateAnnihilator_rank H
    omega
  have nonzeroZ := zp.trans_ne one_ne_zero
  have cf : 0 ≤ coeffHeight F := (Height.mulHeight_pos _).le
  have hh : 0 ≤ planeHeight H := (Height.mulHeight_pos _).le
  by_cases active : ∃ s∈S, u s≠0
  · let E := S ⊓ u.ker
    have dz := mixed F S H u z hom (by have := coordinateAnnihilator_rank S; omega) base
      active ⟨p,ph,nonzeroZ⟩ (fun s hs x hx ↦ by
        rw [doubleLinearSection_polar formula hx (sub hs),zS hs]
        ring)
    rw [ker] at dz
    have du : u.comp S.subtype≠0 := by
      obtain ⟨s,hs,neq⟩ := active
      exact fun zero ↦ neq (DFunLike.congr_fun zero (⟨s,hs⟩ : S))
    have rank := Module.Dual.finrank_ker_add_one_of_ne_zero du
    rw [LinearMap.ker_comp,←Submodule.finrank_map_subtype_eq,Submodule.map_comap_subtype] at rank
    refine Or.inr ⟨E,⟨dim,inf_le_left.trans sub,?_⟩,rank,?_⟩
    · intro x hx v hv
      rw [formula _ (H.add_mem hx (sub hv.1)),formula x hx,map_add,map_add,zS hv.1,show u v=0 from hv.2]
      simp
    · apply le_of_mul_le_mul_right _ (show 0 < planeHeight S from Height.mulHeight_pos _)
      calc
        _ = planeHeight E*planeHeight S^2 := by ring
        _ ≤ d*coeffHeight F*planeHeight S*planeHeight H^2 := dz
        _ ≤ max c d*coeffHeight F*planeHeight S*planeHeight H^2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right c d) cf) (Height.mulHeight_pos _).le) (sq_nonneg _)
        _ = _ := by ring
  · push Not at active
    have mult (x : Vec K n) (hx : x∈H) : u x=z x*u p := by
      have xs : x-z x • p∈S := ker ▸ (show x-z x • p∈H ⊓ z.ker from
        ⟨H.sub_mem hx (H.smul_mem _ ph),by simp [zp]⟩)
      simpa only [map_sub,map_smul,smul_eq_mul,sub_eq_zero] using active _ xs
    have cube (x : Vec K n) (hx : x∈H) : eval x F=u p*(z x)^3 := by
      rw [formula x hx,mult x hx]
      ring
    obtain ⟨v,hv,nv⟩ := nz
    have nup : u p≠0 := fun zero ↦ nv ((cube v hv).trans (by rw [zero,zero_mul]))
    have height := pure F H (u p) z hom base nup ⟨p,ph,nonzeroZ⟩ cube
    rw [ker] at height
    refine Or.inl ⟨⟨dim,sub,?_⟩,height.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) cf) (pow_nonneg hh _))⟩
    intro x hx v hv
    rw [cube _ (H.add_mem hx (sub hv)),cube x hx,map_add,zS hv,add_zero]

/-- The two height estimates apply to the span obtained by the geometric
classification of `Claim.codimensionTwo`, in the given ground-field coordinates. -/
theorem codimTwoFlag_factorHeights (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ (F : Poly K n) (H : Submodule K (Vec K n))
      (A S : Submodule (Alg K) (Vec (Alg K) n)) (R : ℕ), geoForm 3 F →
      normalFlag (geometric F) A S (baseSpace H) R → finrank (Alg K) S+2=n →
      let U := planeFieldPoints K S
      (invariantSection F H U ∧ planeHeight U^3 ≤ C*coeffHeight F*planeHeight H^3) ∨
      ∃ E : Submodule K (Vec K n), invariantSection F H E ∧ finrank K E+1=finrank K U ∧
        planeHeight E*planeHeight U ≤ C*coeffHeight F*planeHeight H^2 := by
  obtain ⟨c,hc,height⟩ := doubleSection_factorHeights K n
  refine ⟨c,hc,?_⟩
  intro F H A S R geo flag width U
  have dh := flag.2.2.1
  obtain ⟨m,rfl⟩ : ∃ m, n=m+1 := ⟨n-1,by omega⟩
  obtain ⟨x,hx,nx⟩ := irreducibleCubic_properHyperplane _ (geo.1.map _) geo.2 _ (by omega : finrank (Alg K) (baseSpace H)=m)
  obtain ⟨_,_,_,_,_,_,_,intrinsic⟩ := codimTwoFlag_doubleFactor (geo.1.map _) flag (by omega) ⟨x,hx,nx⟩
  have ground := sectionTangentLocus_groundPoints intrinsic
  obtain ⟨desc,_⟩ := intrinsicNormalFlag_descends geo.1 flag intrinsic
  have ds : finrank K U=finrank (Alg K) S := by rw [←desc,baseSpace_finrank]
  rw [baseSpace_finrank] at dh
  apply height F U H geo.1 (fun s hs ↦ ((Set.ext_iff.mp ground s).mp hs).1) dh (by omega)
    (fun s hs ↦ ((Set.ext_iff.mp ground s).mp hs).2)
  by_contra! van
  exact nx (baseSpace_vanishesOn H F van x hx)

end DimensionGrowth
