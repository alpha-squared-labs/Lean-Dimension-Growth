/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.PlaneCurveStepanovRegularChart
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.PlaneCurveStepanovParameters
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.ProjectiveCoverResidueCount
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.CharacteristicTwoWeierstrassCount
public import DimensionGrowth.Proofs.Algebra.FiniteFields.FiniteFieldOddCubic
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.GenericHyperplaneDifferential
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import TauCeti.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic

/-! From Stepanov interpolation on one derivative chart to the affine
point bound. A permutation puts a nonzero partial derivative last. Its
zero set on the curve contributes at most d(d−1) rational points. -/

public noncomputable section
open MvPolynomial Module
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]

/-- A nonzero partial derivative cuts out at most d(d−1) distinct
rational points on an integral plane curve, in every characteristic. -/
theorem planeCurve_partialExceptional_card (F : Poly k 2) (irr : Irreducible F)
    (deg : 0 < F.totalDegree) (i : Fin 2) (nz : pderiv i F ≠ 0) :
    (Finset.univ.filter (fun p : Vec k 2 ↦ eval p F = 0 ∧ eval p (pderiv i F) = 0)).card ≤
      F.totalDegree*(F.totalDegree-1) := by
  let E := Finset.univ.filter (fun p : Vec k 2 ↦ eval p F = 0 ∧ eval p (pderiv i F) = 0)
  let φ := AlgHom.pi (fun p : E ↦ aeval p.val : E → Poly k 2 →ₐ[k] k)
  have onto : Function.Surjective φ := by
    choose sep atSelf away using fun p : E ↦ planePoint_separator p.val
    intro f
    refine ⟨∑ p : E, f p • sep p,funext fun z ↦ ?_⟩
    change eval z.val (∑ p : E, f p • sep p)=f z
    simp only [map_sum,smul_eq_C_mul,map_mul,eval_C]
    rw [Finset.sum_eq_single z (fun p _ ne ↦ by
      rw [away p z.val (fun eq ↦ ne (Subtype.ext eq.symm)),mul_zero]) (by simp),atSelf,mul_one]
  have proper : ¬ F ∣ pderiv i F := fun h ↦ by
    have lower := totalDegree_le_of_dvd_of_isDomain h nz
    have upper := totalDegree_pderiv_le i F
    omega
  have zeros (p : E) := (Finset.mem_filter.mp p.property).2
  have size := planeCurve_finiteQuotient_length F (pderiv i F) irr proper φ onto
    (funext fun p ↦ (zeros p).1) (funext fun p ↦ (zeros p).2)
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at size
  exact size.trans (Nat.mul_le_mul_left _ (totalDegree_pderiv_le i F))

private theorem planeCurve_addExceptional (F : Poly k 2) (irr : Irreducible F)
    (deg : 0 < F.totalDegree) (nz : pderiv 1 F ≠ 0) (b : ℝ)
    (regular : ((Finset.univ.filter (fun p : Vec k 2 ↦
      eval p F=0 ∧ eval p (pderiv 1 F) ≠ 0)).card : ℝ) ≤ b) :
    ({p : Vec k 2 | eval p F=0}.ncard : ℝ) ≤ b+(F.totalDegree*(F.totalDegree-1) : ℕ) := by
  let S := Finset.univ.filter (fun p : Vec k 2 ↦ eval p F=0 ∧ eval p (pderiv 1 F)≠0)
  let E := Finset.univ.filter (fun p : Vec k 2 ↦ eval p F=0 ∧ eval p (pderiv 1 F)=0)
  have cover : {p : Vec k 2 | eval p F=0} ⊆ ((S ∪ E : Finset _) : Set _) := by
    intro p hp
    change eval p F=0 at hp
    by_cases h : eval p (pderiv 1 F)=0 <;> simp [S,E,h,hp]
  have size := (Set.ncard_le_ncard cover).trans_eq (Set.ncard_coe_finset _)
  have bound : {p : Vec k 2 | eval p F=0}.ncard ≤ S.card + F.totalDegree*(F.totalDegree-1) :=
    size.trans ((Finset.card_union_le ..).trans (Nat.add_le_add_left
      (planeCurve_partialExceptional_card F irr deg 1 nz) _))
  exact (Nat.cast_le (α:=ℝ).mpr bound).trans (by push_cast; exact add_le_add regular le_rfl)

/-- Every geometrically integral affine plane curve of fixed degree at
least four has at most q + O_d(√q) rational points in every characteristic.
The field threshold and error constant are uniform in the equation. -/
theorem finiteFieldHigherPlane_count (d : ℕ) (hd : 4 ≤ d) : finiteFieldHypersurfaceCountAt 1 d := by
  obtain ⟨Q,C,pos,params⟩ := planeCurve_stepanovParameters d hd
  let D := d*(d-1)
  refine ⟨C+D,max 1 (Q:ℝ),by positivity,le_max_left ..,?_⟩
  intro k _ _ large F deg irr
  let q := Fintype.card k
  have qmin : Q ≤ q := by exact_mod_cast (le_max_right 1 (Q:ℝ)).trans large
  obtain ⟨j,nj⟩ := algebraicallyClosed_irreducible_exists_pderiv irr
  have partialNZ : pderiv j F ≠ 0 := fun h ↦ nj (by simp [geometric,pderiv_map,h])
  let e := Equiv.swap j (1 : Fin 2)
  let G := rename e F
  have dG : G.totalDegree = d := (totalDegree_renameEquiv e F).trans deg
  have irG : Irreducible G := (MulEquiv.irreducible_iff (renameEquiv k e)).mpr (irreducible_of_geometric irr)
  have nz : pderiv 1 G ≠ 0 := by
    rw [←show e j=1 from Equiv.swap_apply_left ..,show G=rename e F from rfl,pderiv_rename e.injective]
    exact fun z ↦ partialNZ ((renameEquiv k e).injective (z.trans (map_zero _).symm))
  obtain ⟨A,J,M,_,_,mp,low,jets,room,cost⟩ := params q qmin (planeCurveRank G)
    (by intro t ht; simpa only [←dG] using planeCurve_filteredRank G irG.ne_zero t (dG ▸ ht))
  have hits := planeCurve_stepanov_regularChart G irG A J M (dG ▸ low) jets (dG ▸ room)
  rw [dG] at hits
  let S := Finset.univ.filter (fun p : Vec k 2 ↦ eval p G=0 ∧ eval p (pderiv 1 G)≠0)
  have scaled : (M:ℝ)*(S.card:ℝ) ≤ ((d*(A+q*J):ℕ):ℝ) := by exact_mod_cast hits
  have regular := le_of_mul_le_mul_left (scaled.trans cost) (by exact_mod_cast mp)
  have all := planeCurve_addExceptional G irG (dG ▸ (by omega : 0<d)) nz _ regular
  rw [dG] at all
  have back (x : Vec k 2) : (x ∘ e.symm) ∘ e = x := funext fun i ↦ by simp
  have count := Set.ncard_le_ncard_of_injOn (s:={x : Vec k 2 | eval x F=0})
    (t:={x : Vec k 2 | eval x G=0}) (fun x ↦ x ∘ e.symm)
    (fun x hx ↦ by change eval (x ∘ e.symm) (rename e F)=0; rwa [eval_rename,back])
    (fun x _ y _ eq ↦ (back x).symm.trans ((congrArg (fun w ↦ w ∘ e) eq).trans (back y)))
  have one : 1 ≤ (q:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=k))
  have absorb := mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr one) (Nat.cast_nonneg D (α:=ℝ))
  refine ⟨Set.toFinite _,?_⟩
  simp only [pow_one,Nat.cast_one,show (1:ℝ)-1/2=1/2 by norm_num,←Real.sqrt_eq_rpow]
  change _ ≤ (q:ℝ)+(C+D)*Real.sqrt q
  exact ((Nat.cast_le (α:=ℝ).mpr count).trans all).trans (by dsimp only [D] at *; linarith)

/-- The finite-field estimate for fixed dimension and degree, including arbitrary residue
characteristic.

The proof reduces to bounded plane sections and bounds the points on the resulting curves.
The proof of Claim 3.17 obtains the point bound from an estimate for the projective closure.

M. Paredes and R. Sasyk, *Uniform bounds for the number of rational points on varieties over
global fields* (2022), Claim 3.17 and its proof (arXiv:2101.12174v4, pp. 16–17). -/
theorem finiteFieldHypersurfaceCount : Claim.finiteFieldHypersurfaceCount := by
  apply finiteFieldHypersurfaceCount_of_higherPlane
  intro δ degree
  obtain ⟨C,Q,cp,large,count⟩ := finiteFieldHigherPlane_count δ degree
  exact ⟨C,Q,cp,large,fun k _ _ size F deg irr _ _ ↦ count k size F deg irr⟩

/-- The fixed-degree projective determinant cover over every number field, together with its
finite-field point estimate.

The cover specializes Theorem 5.2 to unit modulus over number fields. The proof uses the
finite-field chart bound for degrees other than three and a direct cubic estimate in degree
three. The finite-field bound of Claim 3.17 is proved here by plane sections.

M. Paredes and R. Sasyk, *Uniform bounds for the number of rational points on varieties over
global fields* (2022), Theorem 5.2 at unit modulus and Claim 3.17 (arXiv:2101.12174v4, pp. 22 and
16–17). -/
theorem publishedCover : Claim.publishedCover := by
  refine ⟨?_,finiteFieldHypersurfaceCount⟩
  intro K _ _ e δ dim degree
  by_cases cubic : δ=3
  · exact cubic ▸ projectiveCubicCover K e dim
  · exact projectiveCoverAt_of_chartCount K e δ dim degree (finiteFieldHypersurfaceCount e δ dim degree)

end DimensionGrowth
