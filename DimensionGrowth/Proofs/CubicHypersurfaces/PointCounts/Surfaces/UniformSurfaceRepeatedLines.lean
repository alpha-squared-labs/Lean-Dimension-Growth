/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeAffineLines
import all DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeAffineLines
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.IndependentCubicSurfaces
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceLineHeightLayers
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! For a ternary affine surface with integral curve at infinity, a polar bounds
the number of lines in each direction by d(d-1). The degree-uniform curve
estimate controls the sum of reciprocal heights of those directions. -/

public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

private theorem direction_curve_count (K : Type) [Field K] [NumberField K] :
    ∃ H > (0:ℝ), ∀ {d : ℕ} (G : Poly K 3), 3 ≤ d → geoForm d G → ∀ R ≥ (2:ℝ),
      CardBound (atHeight (hypersurface G) R) ((H*(d:ℝ)^2)*R) := by
  obtain ⟨c,cp,curves⟩ := projectiveCurvePointBounds_proved K 2 (by decide)
  obtain ⟨a,ap,log⟩ := logPower_height_bound 12 (by norm_num : (0:ℝ)<1/3)
  refine ⟨c*a,mul_pos cp ap,?_⟩
  intro d G three form R big
  have dim := hypersurface_dimDegree (d:=1) form.1 form.irreducible.ne_zero (by omega : 0<d)
  have count := curves (Ideal.span {G}) d R (projectiveIdeal_of_irreducibleForm form.1 form.irreducible
    (by omega)) dim big (by omega)
  rw [idealPoints_span_form] at count
  have rp : 0<R := by linarith
  have dr : (3:ℝ) ≤ d := by exact_mod_cast three
  have le : 2/(d:ℝ) + 1/3 ≤ 1 := by
    have h : 2/(d:ℝ) ≤ 2/3 := (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
    linarith
  apply count.weaken
  calc
    _ ≤ c*(d:ℝ)^2*R^(2/(d:ℝ))*(a*R^(1/3:ℝ)) := mul_le_mul_of_nonneg_left (log R big) (by positivity)
    _ = (c*a)*(d:ℝ)^2*R^(2/(d:ℝ)+1/3) := by rw [Real.rpow_add rp]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le (by linarith) le).trans_eq
      (Real.rpow_one R)) (by positivity)

private theorem direction_reciprocal_budget (K : Type) [Field K] [NumberField K] (D : ℝ) (dOne : 1≤D) :
    ∃ A > (0:ℝ), ∀ {d : ℕ} (G : Poly K 3), 3≤d → geoForm d G → ∀ B ≥ (2:ℝ),
      let S := (atHeight_finite (hypersurface G) (D*B)).toFinset
      ∑ p ∈ S, p.mulHeight⁻¹ ≤ A*(d:ℝ)^2*Real.log (3*B) := by
  obtain ⟨H, hp, curves⟩ := direction_curve_count K
  have l2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  let a := 1+Real.log D
  have ap : 0<a := by dsimp only [a]; linarith only [Real.log_nonneg dOne]
  let A := H*(3+2*a/Real.log 2)
  refine ⟨A,by dsimp only [A]; positivity,?_⟩
  intro d G three form B big S
  let L := Real.log (3*B)
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  have dp := zero_lt_one.trans_le dOne
  have bigR : 2≤D*B := big.trans (le_mul_of_one_le_left bp.le dOne)
  have curve := curves G three form
  have size := (curve (D*B) bigR).2
  have short := linearHeight_reciprocal_sum (M:=H*(d:ℝ)^2) (one_le_mul_of_one_le_of_one_le dOne bo)
    Projectivization.mulHeight Projectivization.one_le_mulHeight (hypersurface G) curve S
    (fun p h ↦ ((atHeight_finite _ _).mem_toFinset.mp h).1) (by simpa only [S,←Set.ncard_eq_toFinset_card] using size)
  have lo : 1≤L := (by linarith [Real.log_three_gt_d9] : (1:ℝ)≤Real.log 3).trans
    (Real.log_le_log (by norm_num) (by linarith))
  have logs : Real.log (D*B) ≤ a*L := by
    rw [Real.log_mul dp.ne' bp.ne']
    have logB := Real.log_le_log bp (by linarith : B ≤ 3*B)
    dsimp only [a]
    linarith only [logB, le_mul_of_one_le_right (Real.log_nonneg dOne) lo]
  have factor : 2*(1+Real.log (D*B)/Real.log 2)+1 ≤ (3+2*a/Real.log 2)*L := by
    apply (le_of_mul_le_mul_right _ l2)
    field_simp [l2.ne']
    nlinarith only [logs, le_mul_of_one_le_right l2.le lo]
  calc
    _ ≤ 2*(H*(d:ℝ)^2)*(1+Real.log (D*B)/Real.log 2) + H*(d:ℝ)^2 := short
    _ = (H*(d:ℝ)^2)*(2*(1+Real.log (D*B)/Real.log 2)+1) := by ring
    _ ≤ (H*(d:ℝ)^2)*((3+2*a/Real.log 2)*L) := mul_le_mul_of_nonneg_left factor (by positivity)
    _ = _ := by dsimp only [A,L]; ring

/-- All K-lines containing at least two points of the original affine box
together contribute O_K(d⁴ B log(3B)), uniformly as d varies. -/
theorem variableDegreeAffineSurface_repeatedLines (K : Type) [Field K] [NumberField K] :
    ∃ C > (0:ℝ), ∀ {δ : ℕ}, 3≤δ → ∀ F : Poly K 4, F.IsHomogeneous δ → Irreducible F →
      geoForm δ (freezeTrailing (m:=3) (0 : Vec K 1) F) → ∀ B ≥ (2:ℝ),
        CardBound (repeatedAffineLinePoints F B) (C*(δ:ℝ)^4*B*Real.log (3*B)) := by
  let D := (2:ℝ)^finrank ℚ K
  obtain ⟨A,aPos,recips⟩ := direction_reciprocal_budget K D (one_le_pow₀ (by norm_num))
  obtain ⟨c,cOne,lines⟩ := subspaceBox_height_count K 3
  have cp := zero_lt_one.trans_le cOne
  have Dp : 0<D := by dsimp only [D]; positivity
  refine ⟨c*(D+1)*A,by positivity,?_⟩
  intro δ degree F hom irr geo B big
  let n : ℝ := ((δ-1)*δ:ℕ)
  have np : 0<n := by dsimp only [n]; exact_mod_cast Nat.mul_pos (by omega : 0<δ-1) (by omega : 0<δ)
  let E := n*c*(D+1)
  have ep : 0<E := by dsimp only [E]; positivity
  let G := freezeTrailing (m:=3) (0 : Vec K 1) F
  have bOne : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bOne
  let T := (atHeight_finite (hypersurface G) (D*B)).toFinset
  have sum := recips G degree geo B big
  let I (p : Point K 3) := {U∈surfaceLines F | Fin.snoc p.rep (0:K) ∈ U}
  let X (U : Submodule K (Vec K 4)) := {x ∈ integralBox K 3 B | Fin.snoc x 1 ∈ U}
  let S (p : T) := {x | ∃ U∈I p.val, x∈X U}
  have each (p : T) : CardBound (S p) ((E*B)*p.val.mulHeight⁻¹) := by
    have bound := surfaceLines_through_nonvertex hom irr (by omega) (Fin.snoc p.val.rep 0)
      (fixedDegree_noVertexAtInfinity F geo (by omega) p.val)
    have addPos : 0≤c*(1+B/p.val.mulHeight) := by positivity
    have per (U : I p.val) : CardBound (X U.val) (c*(1+B/p.val.mulHeight)) := by
      rcases (X U.val).eq_empty_or_nonempty with empty | ⟨a,ha⟩
      · rw [empty]; exact ⟨Set.finite_empty,by simpa using addPos⟩
      have bnd := lines (K ∙ p.val.rep) 0 (finrank_span_singleton p.val.rep_ne_zero) a B bOne
      rw [planeHeight_pointSpan,Nat.zero_add,pow_zero,pow_one] at bnd
      exact bnd.subset fun x hx ↦ ⟨affineLine_in_direction _ U.property.1.1 _ U.property.2 ha.2 hx.2,hx.1⟩
    have allPts := cardBound_of_set_cover bound (S p) (fun U ↦ X U.val)
      (by rintro x ⟨U,hU,on⟩; exact ⟨⟨U,hU⟩,on⟩) addPos per
    apply allPts.weaken
    rw [←div_eq_mul_inv,le_div_iff₀ p.val.mulHeight_pos]
    have ht := ((atHeight_finite _ _).mem_toFinset.mp p.property).2
    change n*(c*(1+B/p.val.mulHeight))*p.val.mulHeight≤E*B
    calc
      _ = (n*c)*(p.val.mulHeight+B) := by field_simp
      _ ≤ (n*c)*(D*B+B) := mul_le_mul_of_nonneg_left (add_le_add ht le_rfl) (mul_nonneg np.le cp.le)
      _ = _ := by dsimp only [E]; ring
  have sub : repeatedAffineLinePoints F B ⊆ ⋃ p : T,S p := by
    rintro x ⟨hx,U,line,ux,y,hy,uy,ne⟩
    let p := Projectivization.mk K (x-y) (sub_ne_zero.mpr ne)
    obtain ⟨a,rep⟩ := Projectivization.exists_smul_eq_mk_rep K (x-y) (sub_ne_zero.mpr ne)
    change (a:K) • (x-y)=p.rep at rep
    have dif : Fin.snoc (α:=fun _ ↦ K) x 1-Fin.snoc y 1=Fin.snoc (x-y) 0 := by
      funext i; cases i using Fin.lastCases <;> simp only [Pi.sub_apply,Fin.snoc_last,Fin.snoc_castSucc,sub_self]
    have multiple : (a:K) • Fin.snoc (α:=fun _ ↦ K) (x-y) 0=Fin.snoc p.rep 0 := by
      rw [←rep]; funext i; cases i using Fin.lastCases <;> simp only [Pi.smul_apply,Fin.snoc_last,Fin.snoc_castSucc,smul_zero]
    have dir : Fin.snoc p.rep (0:K) ∈ U := multiple ▸ U.smul_mem (a:K) (dif ▸ U.sub_mem ux uy)
    have vanish : eval p.rep G=0 := by
      rw [show G=freezeTrailing (0 : Vec K 1) F from rfl,eval_freezeTrailing,Fin.append_right_eq_snoc]
      exact line.2 _ dir
    have ht : p.mulHeight≤D*B := by rw [Projectivization.mulHeight_mk]; exact integralBox_difference_height bOne hx hy
    exact Set.mem_iUnion.mpr ⟨⟨p,(atHeight_finite _ _).mem_toFinset.mpr ⟨vanish,ht⟩⟩,U,⟨line,dir⟩,hx,ux⟩
  have fin := Set.finite_iUnion fun p ↦ (each p).1
  refine ⟨fin.subset sub,?_⟩
  calc
    _ ≤ ∑ p : T,((S p).ncard:ℝ) := by
      exact_mod_cast (Set.ncard_le_ncard sub fin).trans (Set.ncard_iUnion_le_of_fintype S)
    _ ≤ ∑ p : T,(E*B)*p.val.mulHeight⁻¹ := Finset.sum_le_sum fun p _ ↦ (each p).2
    _ = (E*B)*∑ p∈T,p.mulHeight⁻¹ := by rw [←Finset.mul_sum, Finset.sum_coe_sort T (fun p : Point K 3 ↦ p.mulHeight⁻¹)]
    _ ≤ (E*B)*(A*(δ:ℝ)^2*Real.log (3*B)) := mul_le_mul_of_nonneg_left sum (mul_nonneg ep.le bp.le)
    _ = (c*(D+1)*A)*(n*(δ:ℝ)^2)*B*Real.log (3*B) := by dsimp only [E]; ring
    _ ≤ _ := by
      have nd : n ≤ (δ:ℝ)^2 := by
        dsimp only [n]
        exact_mod_cast ((Nat.mul_le_mul_right δ (Nat.sub_le δ 1)).trans_eq (sq δ).symm)
      rw [show (δ:ℝ)^4 = (δ:ℝ)^2*(δ:ℝ)^2 by ring]
      gcongr
      exact Real.log_nonneg (by linarith)

end DimensionGrowth
