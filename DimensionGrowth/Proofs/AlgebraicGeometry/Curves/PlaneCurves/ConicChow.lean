/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames
public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.PluckerContraction
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! The normalized Chow equation of a plane quadratic section of projective
three-space. The incidence test includes lines lying in the plane. -/

public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

private theorem pair_coefficients {n : ℕ} {v w : Vec k n} (ind : LinearIndependent k ![v,w])
    {a b : k} (sum : a • v + b • w = 0) : a = 0 ∧ b = 0 := by
  have all := Fintype.linearIndependent_iff.mp ind ![a,b] (by simpa [Fin.sum_univ_two] using sum)
  exact ⟨all 0, all 1⟩

/-- A homogeneous quadratic has a zero on every projective line over an
algebraically closed field of characteristic zero, including if its
restriction vanishes identically. -/
theorem geometricLine_meets_quadric [IsAlgClosed k] [CharZero k] {n : ℕ} (Q : Poly k n)
    (hom : Q.IsHomogeneous 2) {v w : Vec k n} (ind : LinearIndependent k ![v,w]) :
    ∃ x ∈ Submodule.span k ({v,w} : Set _), x ≠ 0 ∧ eval x Q = 0 := by
  by_cases zero : eval w Q = 0
  · exact ⟨w, Submodule.subset_span (by simp), ind.ne_zero 1, zero⟩
  obtain ⟨P⟩ := quadraticPolar_exists hom
  let a := P.form w w
  let b := P.form v w + P.form w v
  let c := P.form v v
  have ha : a ≠ 0 := by
    change P.form w w ≠ 0
    rw [P.diagonal]; exact mul_ne_zero (by norm_num) zero
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (b^2-4*a*c) (by decide : 0 < 2)
  let t := (d-b)/(2*a)
  have ht : c + b*t + a*t^2 = 0 := by
    dsimp only [t]
    field_simp [ha]
    linear_combination hd
  let x := v + t • w
  refine ⟨x, Submodule.mem_span_pair.mpr ⟨1,t,by simp [x]⟩, ?_, ?_⟩
  · intro h
    exact one_ne_zero (pair_coefficients ind (show (1:k) • v + t • w = 0 by simpa [x] using h)).1
  · have val := P.diagonal x
    simp only [x, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul] at val
    dsimp only [a,b,c] at ht
    linear_combination (ht - val) / 2

private theorem contraction_map {E : Type} [Field E] (ι : k →+* E) (y : Vec k 4) :
    (pluckerContraction y).map ι = pluckerContraction (ι ∘ y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pluckerContraction]

@[expose] def pluckerRelation (k : Type) [Field k] : Poly k 6 :=
  X 0 * X 5 - X 1 * X 4 + X 2 * X 3

theorem pluckerRelation_homogeneous : (pluckerRelation k).IsHomogeneous 2 :=
  ((IsHomogeneous.mul (isHomogeneous_X k 0) (isHomogeneous_X k 5)).sub
    (IsHomogeneous.mul (isHomogeneous_X k 1) (isHomogeneous_X k 4))).add
    (IsHomogeneous.mul (isHomogeneous_X k 2) (isHomogeneous_X k 3))

@[expose] def pluckerMixedIndex : Fin 6 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 5 1

theorem pluckerRelation_mixedCoeff : (pluckerRelation k).coeff pluckerMixedIndex = 1 := by
  have h₁ : Finsupp.single (1 : Fin 6) 1 + Finsupp.single 4 1 ≠ pluckerMixedIndex := by
    intro eq
    have h := DFunLike.congr_fun eq 0
    norm_num [pluckerMixedIndex,Finsupp.single_apply] at h
  have h₂ : Finsupp.single (2 : Fin 6) 1 + Finsupp.single 3 1 ≠ pluckerMixedIndex := by
    intro eq
    have h := DFunLike.congr_fun eq 0
    norm_num [pluckerMixedIndex,Finsupp.single_apply] at h
  simp [pluckerRelation, X, coeff_monomial, h₁,h₂]
  rfl

private theorem relation_zero (v w : Vec k 4) : eval (pluckerSix v w) (pluckerRelation k) = 0 := by
  simp [pluckerRelation,pluckerSix]
  ring

/-- Contracting a test line with the plane normal detects precisely its
geometric incidence with the plane conic, also for lines inside the plane. -/
theorem planeQuadric_line_incidence [IsAlgClosed k] [CharZero k] (y : Vec k 4) (Q : Poly k 4)
    (hom : Q.IsHomogeneous 2) (v w : Vec k 4) (ind : LinearIndependent k ![v,w]) :
    eval (dot y v • w - dot y w • v) Q = 0 ↔
      ∃ x : Vec k 4, (dot y x = 0 ∧ eval x Q = 0) ∧ x ≠ 0 ∧ x ∈ Submodule.span k ({v,w} : Set _) := by
  let m : Vec k 4 →ₗ[k] k := {
    toFun := dot y
    map_add' := dotProduct_add y
    map_smul' := fun a x ↦ dotProduct_smul a y x }
  let z := m v • w - m w • v
  change eval z Q = 0 ↔ ∃ x, (m x = 0 ∧ eval x Q = 0) ∧ x ≠ 0 ∧ _
  constructor
  · intro hz
    by_cases nz : z ≠ 0
    · exact ⟨z, ⟨by simp [z,mul_comm],hz⟩, nz, Submodule.mem_span_pair.mpr
        ⟨-m w,m v,by simp [z,sub_eq_add_neg,add_comm]⟩⟩
    have coeff := pair_coefficients ind (a := -m w) (b := m v) (by simpa [z,sub_eq_add_neg,add_comm] using not_ne_iff.mp nz)
    obtain ⟨x,hx,nx,hq⟩ := geometricLine_meets_quadric Q hom ind
    obtain ⟨a,b,hab⟩ := Submodule.mem_span_pair.mp hx
    refine ⟨x,⟨?_,hq⟩,nx,hx⟩
    rw [← hab, map_add, map_smul, map_smul, coeff.2, neg_eq_zero.mp coeff.1]
    simp
  · rintro ⟨x,⟨hx,hq⟩,nx,mem⟩
    obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp mem
    simp only [map_add, map_smul, smul_eq_mul] at hx
    by_cases nb : b ≠ 0
    · have eq : b • z = m v • (a • v + b • w) := by
        ext i
        simp only [z,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul]
        linear_combination -(v i) * hx
      have ev := congrArg (fun u ↦ eval u Q) eq
      simp only [hom.eval_smul, hq,mul_zero] at ev
      exact (mul_eq_zero.mp ev).resolve_left (pow_ne_zero _ nb)
    · have bz := not_ne_iff.mp nb
      subst b
      simp only [zero_smul,add_zero] at nx hq
      have na : a ≠ 0 := fun eq ↦ nx (by rw [eq,zero_smul])
      have mv := (mul_eq_zero.mp (show a*m v = 0 by simpa using hx)).resolve_left na
      have qv := (mul_eq_zero.mp ((hom.eval_smul a v).symm ▸ hq)).resolve_left (pow_ne_zero _ na)
      simp [z,mv,← neg_smul,hom.eval_smul,qv]

/-- A plane quadratic with nonzero restriction admits a normalized quadratic
Chow form over its field of definition. -/
theorem planeQuadric_chow {K : Type} [Field K] [CharZero K] (y : Vec K 4) (Q : Poly K 4)
    (hom : Q.IsHomogeneous 2) (ny : y ≠ 0)
    (proper : ∃ u : Vec (Alg K) 4, dot (algebraMap K (Alg K) ∘ y) u = 0 ∧ eval u (geometric Q) ≠ 0) :
    ∃ Ψ : Poly K 6, chowConic (K := K)
      {z | dot (algebraMap K (Alg K) ∘ y) z = 0 ∧ eval z (geometric Q) = 0} Ψ := by
  let L := (pluckerContraction y).mulVecLin
  let P := linearPullback L Q
  let Ψ := P - C (P.coeff pluckerMixedIndex) * pluckerRelation K
  let ι := algebraMap K (Alg K)
  have rel : MvPolynomial.map ι (pluckerRelation K) = pluckerRelation (Alg K) := by simp [pluckerRelation]
  have base : L.toMatrix'.map ι = pluckerContraction (ι ∘ y) := by simpa [L] using contraction_map ι y
  have value (v w : Vec (Alg K) 4) : eval (pluckerSix v w) (MvPolynomial.map ι Ψ) =
      eval (dot (ι ∘ y) v • w - dot (ι ∘ y) w • v) (geometric Q) := by
    simp only [Ψ,map_sub,map_mul,rel,relation_zero,mul_zero,sub_zero,P,linearPullback_baseChange,base,
      eval_linearPullback,Matrix.mulVecLin_apply,pluckerContraction_value]
    rfl
  refine ⟨Ψ,(homogeneous_linearPullback L hom).sub (pluckerRelation_homogeneous.C_mul _),?_,?_,?_⟩
  · obtain ⟨u,hu,nu⟩ := proper
    obtain ⟨i,hi⟩ : ∃ i, y i ≠ 0 := by
      by_contra! h
      exact ny (funext h)
    let v : Vec (Alg K) 4 := Pi.single i 1
    have hv : dot (ι ∘ y) v = ι (y i) := by simp [v,dot,Pi.single_apply,mul_ite]
    intro zero
    have ev := value v u
    have gh : (geometric Q).IsHomogeneous 2 := hom.map ι
    rw [zero,map_zero,map_zero,hu,zero_smul,sub_zero,hv,gh.eval_smul] at ev
    exact mul_ne_zero (pow_ne_zero _ (fun hz ↦ hi (ι.injective (hz.trans ι.map_zero.symm)))) nu ev.symm
  · change Ψ.coeff pluckerMixedIndex = 0
    simp [Ψ,coeff_C_mul,pluckerRelation_mixedCoeff]
  · intro v w ind
    change eval (pluckerSix v w) (MvPolynomial.map ι Ψ) = 0 ↔ _
    rw [value]
    exact planeQuadric_line_incidence _ _ (hom.map _) v w ind

end DimensionGrowth
