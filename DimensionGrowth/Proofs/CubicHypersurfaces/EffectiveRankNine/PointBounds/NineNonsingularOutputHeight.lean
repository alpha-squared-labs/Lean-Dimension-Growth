/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightHessianHeight
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FixedFamilies.NonsingularOutputSectionVertex
import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinarySectionDiscriminant
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ContainedLinearSpaces
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ScalarHeights

/-! The height of the original section vertex for a single nonsingular
binary output in nine effective variables, at transverse ranks five and six. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- At a point of a hyperplane, the Hessian takes the section vertex
into the annihilator of the hyperplane. Its rank can exceed the
ambient codimension of the section vertex by at most one. -/
theorem sectionVertex_hessianRank {k : Type} [Field k] [Infinite k] {n : ℕ} (F : Poly k n)
    (H : Submodule k (Vec k n)) (hyper : finrank k H+1=n) (x : Vec k n) (hx : x∈H) :
    (hessian F x).rank + finrank k (sectionVertexSpace F H) ≤ n+1 := by
  let V := sectionVertexSpace F H
  let M := hessian F x
  let T := M.mulVecLin.comp V.subtype
  have image : LinearMap.range T ≤ coordinateAnnihilator H := by
    rintro _ ⟨v,rfl⟩
    apply (mem_coordinateAnnihilator _ _).mpr
    intro w hw
    change (M *ᵥ v.val) ⬝ᵥ w=0
    exact (dotProduct_comm _ _).trans ((hessian_doublePolar F w v.val x).trans
      (polar_vanishes_on_subspace (F:=polar F v.val) (U:=H) v.property.2 hw x hx))
  have ker : T.ker.map V.subtype ≤ M.mulVecLin.ker := by
    rintro _ ⟨v,hv,rfl⟩
    exact hv
  have ki := Submodule.finrank_mono ker
  rw [Submodule.finrank_map_subtype_eq] at ki
  have im := Submodule.finrank_mono image
  have ann : finrank k (coordinateAnnihilator H)=1 :=
    Nat.add_left_cancel ((coordinateAnnihilator_rank H).trans hyper.symm)
  change finrank k T.range ≤ finrank k (coordinateAnnihilator H) at im
  rw [ann] at im
  have narrow := T.finrank_range_add_finrank_ker
  have total := M.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at total
  change M.rank + finrank k M.mulVecLin.ker=n at total
  change finrank k T.ker ≤ finrank k M.mulVecLin.ker at ki
  change finrank k T.range + finrank k T.ker = finrank k V at narrow
  change M.rank + finrank k V ≤ n+1
  omega

private theorem nineNonsingular_heightBudget {c f v h e B : ℝ}
    (hc : 1 ≤ c) (hf : 0 < f) (hv : 0 < v) (hh : 0 < h) (he : 0 < e) (hb : 0 < B)
    (low : f ≤ c*B^(19/25:ℝ)) (long : B ≤ c*v) (det : v^2*h^4 ≤ c*f^9)
    (out : e ≤ c*f*h) : e ≤ c^5*B^(197/100:ℝ) := by
  have cp := zero_lt_one.trans_le hc
  have coef := Real.log_le_log hf low
  rw [Real.log_mul cp.ne' (Real.rpow_pos_of_pos hb _).ne',Real.log_rpow hb] at coef
  have grid := Real.log_le_log hb long
  rw [Real.log_mul cp.ne' hv.ne'] at grid
  have flag := Real.log_le_log (mul_pos (pow_pos hv _) (pow_pos hh _)) det
  rw [Real.log_mul (pow_pos hv _).ne' (pow_pos hh _).ne',Real.log_mul cp.ne' (pow_pos hf _).ne',
    Real.log_pow,Real.log_pow,Real.log_pow] at flag
  have vertex := Real.log_le_log he out
  rw [Real.log_mul (mul_pos cp hf).ne' hh.ne',Real.log_mul cp.ne' hf.ne'] at vertex
  apply (Real.log_le_log_iff he (mul_pos (pow_pos cp _) (Real.rpow_pos_of_pos hb _))).mp
  rw [Real.log_mul (pow_pos cp _).ne' (Real.rpow_pos_of_pos hb _).ne',Real.log_pow,Real.log_rpow hb]
  norm_num at flag ⊢
  linarith [Real.log_nonneg hc]

/-- The three arithmetic inputs are the Hessian flag determinant, the
geometric binary-output determinant and the original vertex minima.
The sole generic-rank witness may be over the algebraic closure. -/
theorem nineNonsingularOutput_originalHeight (input : Claim.hessianFlagHeight)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10 ≤ n) (A₀ : ℝ) (one : 1 ≤ A₀) :
    ∃ D ≥ (1:ℝ), ∀ (F : Poly K n) (B : ℝ) (H : Submodule K (Vec K n))
      (E S : Submodule (Alg K) (Vec (Alg K) n)), geoForm 3 F → effective F=9 → 2 ≤ B →
      shortFree F (A₀*B) → coeffHeight F ≤ A₀*B^(19/25:ℝ) →
      (∃ x, 9 ≤ (hessian (geometric F) x).rank) → oneBinaryOutput (geometric F) E S (baseSpace H) →
      finrank (Alg K) S+3=n → finrank K (sectionVertexSpace F H)+4=n ∧
        planeHeight (sectionVertexSpace F H) ≤ D*B^(197/100:ℝ) := by
  obtain ⟨a,height⟩ := input K n
  obtain ⟨d,_,minima⟩ := shortFree_vertexHeight K n
  obtain ⟨b,_,binary⟩ := nonsingularOutput_originalVertexHeight K n
  let c := max (max A₀ d) (max a b)
  have ac : A₀ ≤ c := (le_max_left ..).trans (le_max_left ..)
  have dc : d ≤ c := (le_max_right ..).trans (le_max_left ..)
  have hc : a ≤ c := (le_max_left ..).trans (le_max_right ..)
  have bc : b ≤ c := (le_max_right ..).trans (le_max_right ..)
  refine ⟨c^5,one_le_pow₀ (one.trans ac),?_⟩
  intro F B H E S geo eff big free low generic output dimS
  obtain ⟨x,rank⟩ := generic
  obtain ⟨y,hi⟩ := hessianRank_groundWitness (algebraMap K (Alg K)) F x rank
  have point := ((hessianRank_le_effective geo.1 y).trans_eq eff).antisymm hi
  obtain ⟨_,dimE,hE⟩ := binary F H E S geo.1 output
  have size : finrank K (sectionVertexSpace F H)+4=n := by omega
  have hyper : finrank K H+1=n := by simpa only [baseSpace_finrank] using output.2.2.1
  have drop (z : Vec K n) (hz : z∈H) : (hessian F z).rank ≤ 5 := by
    have bound := sectionVertex_hessianRank F H hyper z hz
    omega
  have flag := height F H 9 5 geo eff hyper ⟨y,point⟩ drop (by decide)
  have grid := minima F A₀ B one (by linarith) free
  rw [eff] at grid
  have bo : 1 ≤ B := by linarith
  have long : B ≤ d*planeHeight (kernelSpace F) := (show B ≤ B^(n-9) by
    simpa only [pow_one] using pow_le_pow_right₀ bo (show 1 ≤ n-9 by omega)).trans grid
  have pos (T : Submodule K (Vec K n)) : 0 < planeHeight T := Height.mulHeight_pos _
  have cf : 0 < coeffHeight F := Height.mulHeight_pos _
  refine ⟨size,nineNonsingular_heightBudget (one.trans ac) cf (pos _) (pos _) (pos _) (by linarith)
    (low.trans (mul_le_mul_of_nonneg_right ac (Real.rpow_nonneg (by linarith) _)))
    (long.trans (mul_le_mul_of_nonneg_right dc (pos _).le))
    (flag.trans (mul_le_mul_of_nonneg_right hc (pow_nonneg cf.le _)))
    (hE.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right bc cf.le) (pos _).le))⟩

end DimensionGrowth
