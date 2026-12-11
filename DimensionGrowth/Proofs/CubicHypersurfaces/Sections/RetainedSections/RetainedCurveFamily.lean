/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.RetainedSections.RetainedClassCut
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.SurfaceCurveCover
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicPencilCharts
import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.AffinePolynomialTests
import Mathlib.Algebra.MvPolynomial.Funext

/-! Decompose the actual degree-bounded retained cut in the original
projective chart. The degrees, primeness and covering statements concern
the same family, chosen after the prime and residue. -/

public noncomputable section
open Filter NumberField MvPolynomial
open scoped Classical BigOperators
namespace DimensionGrowth

theorem originalCut_curveFamily {K : Type} [Field K] [NumberField K] {f G : Poly K 3}
    (deg : f.totalDegree = 3) (sm : smoothTop f) (proper : ¬geometric f ∣ geometric G) :
    ∃ (r : ℕ) (I : Fin r → Ideal (Poly K 4)) (δ : Fin r → ℕ),
      (∑ j, δ j) ≤ G.totalDegree*3 ∧ (∀ j, IsProjectiveIdeal (I j)) ∧
      (∀ j, 0 < δ j) ∧ (∀ j, DimDegree (I j) 1 (δ j)) ∧ (∀ j, affineCubicClosure f 1 0 ∈ I j) ∧
      ∀ x : Vec K 3, eval x f = 0 → eval x G = 0 → ∃ j, Fin.snoc x 1 ∈ zeroLocus K (I j) := by
  let rot := finRotate 4
  let H := rename rot.symm (homogenized G G.totalDegree)
  let F := affineCubicClosure f 1 0
  have hom : H.IsHomogeneous G.totalDegree :=
    IsHomogeneous.rename_isHomogeneous (homogenized_homogeneous G G.totalDegree)
  have value (x : Vec K 3) : eval (Fin.snoc x 1) H = eval x G := by
    rw [show H = _ from rfl,eval_rename,Fin.snoc_eq_cons_rotate]
    have coord : (Fin.cons (1:K) x ∘ finRotate 4) ∘ rot.symm = Fin.cons (1:K) x := by
      funext i; simp [rot,Function.comp]
    change eval ((Fin.cons (1:K) x ∘ rot) ∘ rot.symm) _ = _
    rw [coord]; exact homogenized_atOne G le_rfl x
  let φ := freezeTrailing (m := 3) (1 : Vec K 1)
  have eqF : φ F = f := MvPolynomial.funext fun x ↦ by
    simpa only [φ,eval_freezeTrailing,Pi.one_def,Fin.append_right_eq_snoc,F,one_smul,add_zero]
      using (affineCubicClosure_chartValue f deg 1 0 x)
  have eqH : φ H = G := MvPolynomial.funext fun x ↦ by
    simpa only [φ,eval_freezeTrailing,Pi.one_def,Fin.append_right_eq_snoc] using value x
  have independent : ¬F ∣ H := by
    intro dvd
    have affine := map_dvd φ dvd
    rw [eqF,eqH] at affine
    exact proper (map_dvd (MvPolynomial.map (algebraMap K (Alg K))) affine)
  obtain ⟨r,I,δ,budget,prime,pos,degree,inside,parts⟩ := cubicSection_curveFamily
    (affineCubicClosure_geo deg sm 1 one_ne_zero 0) hom independent
  refine ⟨r,I,δ,budget,prime,pos,degree,inside,?_⟩
  intro x on cut
  have nz : Fin.snoc (α := fun _ ↦ K) x 1 ≠ 0 := fun zero ↦ one_ne_zero
    (by simpa only [Fin.snoc_last,Pi.zero_apply] using congrFun zero (Fin.last 3))
  apply parts _ nz _ ((value x).trans cut)
  simpa [F,on] using affineCubicClosure_chartValue f deg 1 0 x

/-- The retained points lie on a K-integral curve family in their
original coordinates of total degree O(B^(1/11+η)). -/
theorem retainedSurface_curveFamily (bounds : Claim.otherPrimesGain) (gain : Claim.localSmithGain)
    (K : Type) [Field K] [NumberField K] {A c η : ℝ} (hA : 1 ≤ A) (hc : 0 < c) (hη : 0 < η) :
    ∃ D > (0:ℝ), ∀ᶠ B : ℝ in atTop, ∀ f : Poly (𝓞 K) 3,
      let g := map (algebraMap (𝓞 K) K) f
      f.totalDegree = 3 → smoothTop g → largeCoefficients g (B^A) →
      c*B^((19/25:ℝ)*(1-1/10000)) ≤ weightedCoefficientHeight f B →
      ∀ (k : Type) [Field k] [Fintype k] (red : 𝓞 K →+* k), Function.Surjective red →
      5 < ringChar k → (map red f).totalDegree = 3 → Irreducible (geometric (map red f)) →
      let P := ((RingHom.ker red).absNorm:ℝ)
      B^(9/22:ℝ) ≤ P → P ≤ 2*B^(9/22:ℝ) → ∀ (r : Vec k 3) (Y : ℝ),
      (retainedClassPoints red f B Y r).Nonempty →
      ∃ (m : ℕ) (I : Fin m → Ideal (Poly K 4)) (δ : Fin m → ℕ),
        (∑ i, (δ i:ℝ)) ≤ D*B^(1/11+η:ℝ) ∧ (∀ i, IsProjectiveIdeal (I i)) ∧
        (∀ i, 0 < δ i) ∧ (∀ i, DimDegree (I i) 1 (δ i)) ∧ (∀ i, affineCubicClosure g 1 0 ∈ I i) ∧
        ∀ a ∈ retainedClassPoints red f B Y r, ∃ i,
          Fin.snoc (fun j ↦ (a j:K)) 1 ∈ zeroLocus K (I i) := by
  obtain ⟨D,hD,cuts⟩ := retainedSurface_classCut bounds gain K hA hc hη
  refine ⟨3*D,by positivity,?_⟩
  filter_upwards [cuts] with B cut
  intro f g deg sm size high k _ _ red sur ch dh ir P lo hi r Y ne
  obtain ⟨G,proper,on,order⟩ := cut f deg sm size high k red sur ch dh ir lo hi r Y ne
  have dg : g.totalDegree = 3 := by
    simpa only [g,totalDegree,support_map_of_injective f RingOfIntegers.coe_injective] using deg
  obtain ⟨m,I,δ,budget,pr,pos,dim,inside,parts⟩ := originalCut_curveFamily dg sm proper
  refine ⟨m,I,δ,?_,pr,pos,dim,inside,?_⟩
  · have b : (∑ i, (δ i:ℝ)) ≤ (G.totalDegree:ℝ)*3 := by exact_mod_cast budget
    exact b.trans ((mul_le_mul_of_nonneg_right order (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring))
  · intro a ha
    apply parts _ _ (on a ha)
    change eval ((algebraMap (𝓞 K) K) ∘ a) (map _ f) = 0
    rw [← MvPolynomial.map_eval,ha.1.1.1,map_zero]

end DimensionGrowth
