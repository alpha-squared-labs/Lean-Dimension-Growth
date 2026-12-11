/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.TernaryTangentPairs
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! A bounded nonzero equation on triples of columns whose nonvanishing
ensures a smooth ternary section. The three charts normalize one marked
projective coordinate to one and recover its column polynomially. -/

@[expose] public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

def ternaryFrameEntries {R : Type*} (A : Fin 3 → Vec R n) (p : Fin (3*n)) : R :=
  A (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

def ternaryFrameMap (A : Fin 3 → Vec k n) := (Matrix.of A)ᵀ.mulVecLin

theorem restricted_eq_linearPullback (F : Poly k n) (A : Fin 3 → Vec k n) :
    restricted F A = linearPullback (ternaryFrameMap A) F := by
  simp [ternaryFrameMap,linearPullback,restricted,Matrix.toMatrix'_mulVecLin,MvPolynomial.aeval_def]
  rfl

private def restoredColumns {R : Type*} [CommRing R] (j : Fin 3) (v w x : Vec R n) (t : Vec R 2) :
    Fin 3 → Vec R n := fun i ↦
  ![v,w,fun l ↦ x l - t 0 * v l - t 1 * w l] ((Equiv.swap j 2) i)

private def restoredPolynomials (j : Fin 3) : Fin (3*n) → Poly k ((n+n+n)+2) :=
  ternaryFrameEntries (restoredColumns j (fun l ↦ X ((tripleFirst l).castAdd 2))
    (fun l ↦ X ((tripleSecond l).castAdd 2)) (fun l ↦ X ((tripleLast l).castAdd 2))
    (fun h ↦ X (h.natAdd (n+n+n))))

private theorem restoredPolynomials_degree (j : Fin 3) (p : Fin (3*n)) :
    (restoredPolynomials (k := k) j p).totalDegree ≤ 2 := by
  dsimp only [restoredPolynomials,restoredColumns,ternaryFrameEntries]
  generalize (Equiv.swap j 2) (finProdFinEquiv.symm p).1 = i
  fin_cases i
  · simp
  · simp
  · apply (totalDegree_sub ..).trans
    exact max_le ((totalDegree_sub ..).trans (max_le (by simp) ((totalDegree_mul ..).trans (by simp))))
      ((totalDegree_mul ..).trans (by simp))

private theorem restoredPolynomials_value (j : Fin 3) (v w x : Vec k n) (t : Vec k 2) (p : Fin (3*n)) :
    eval (Fin.append (Fin.append (Fin.append v w) x) t) (restoredPolynomials j p) =
      ternaryFrameEntries (restoredColumns j v w x t) p := by
  dsimp only [restoredPolynomials,restoredColumns,ternaryFrameEntries]
  generalize (Equiv.swap j 2) (finProdFinEquiv.symm p).1 = i
  fin_cases i <;> simp [tripleFirst,tripleSecond,tripleLast,Fin.append_left,Fin.append_right,-Fin.natAdd_eq_addNat]

private theorem markedSection_parametrized {F : Poly k n} (hom : F.IsHomogeneous 3)
    (A : Fin 3 → Vec k n) (p : Vec k 3) (j : Fin 3) (pj : p j ≠ 0)
    (hp : p ∈ singularCone (restricted F A)) :
    ternaryFrameEntries A ∈ parametrizedImage (ternaryTangentPairs F).carrier (restoredPolynomials j) := by
  let L := ternaryFrameMap A
  let u := (p j)⁻¹ • p
  have uj : u j = 1 := inv_mul_cancel₀ pj
  let G := linearPullback L F
  have hg : G.IsHomogeneous 3 := homogeneous_linearPullback L hom
  have h : p ∈ singularCone G := by simpa only [G,L,← restricted_eq_linearPullback] using hp
  have hu : u ∈ singularCone G := ⟨by rw [hg.eval_smul,h.1,mul_zero],fun i ↦ by
    rw [(show (pderiv i G).IsHomogeneous 2 from hg.pderiv).eval_smul,h.2 i,mul_zero]⟩
  let x := L u
  obtain ⟨on,orth⟩ := (singular_linearPullback_iff L F u).mp hu
  have row (i : Fin 3) : L (Pi.single i 1) = A i := by
    funext l; simp [L,ternaryFrameMap,Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite]
  let σ : Equiv.Perm (Fin 3) := Equiv.swap j 2
  let v := A (σ 0)
  let w := A (σ 1)
  let t : Vec k 2 := ![u (σ 0),u (σ 1)]
  let z := Fin.append (Fin.append v w) x
  have triple : z ∈ (ternaryTangentPairs F).carrier := by
    apply (ternaryTangentPairs_mem F z).mpr
    simpa only [z,tripleFirst,tripleSecond,tripleLast,Function.comp_def,Fin.append_left,Fin.append_right] using
      And.intro on (And.intro (orth v ⟨_,row (σ 0)⟩) (orth w ⟨_,row (σ 1)⟩))
  have last (l) : x l - t 0 * v l - t 1 * w l = A (σ 2) l := by
    change (∑ i, A i l * u i) - u (σ 0)*A (σ 0) l - u (σ 1)*A (σ 1) l = A (σ 2) l
    rw [← Equiv.sum_comp σ (fun i ↦ A i l*u i),Fin.sum_univ_three,show u (σ 2) = 1 by simpa [σ] using uj]
    ring
  have columns : restoredColumns j v w x t = A := by
    funext i l
    obtain ⟨h,rfl⟩ := σ.surjective i
    change (![v,w,fun l ↦ x l-t 0*v l-t 1*w l] (σ (σ h))) l = _
    rw [show σ (σ h) = h by simp [σ]]
    fin_cases h <;> first | rfl | exact last l
  exact ⟨z,triple,t,funext fun q ↦ (restoredPolynomials_value j v w x t q).trans
    (congrArg (fun M ↦ ternaryFrameEntries M q) columns)⟩

/-- The degree bound is chosen before the algebraically closed field and
the cubic. Every bad frame is a zero of the certificate. -/
theorem ternarySection_certificate (n : ℕ) (hn : 3 ≤ n) :
    ∃ D : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] (F : Poly k n), F.IsHomogeneous 3 → F ≠ 0 →
      dimAtMost (singularCone F) (n-3:ℕ) →
      ∃ P : Poly k (3*n), P ≠ 0 ∧ P.totalDegree ≤ D ∧
        ∀ A : Fin 3 → Vec k n, eval (ternaryFrameEntries A) P ≠ 0 → ∀ u ∈ singularCone (restricted F A), u = 0 := by
  classical
  obtain ⟨b,bound⟩ := parametrizedImage_complexity (n+n+n) 2 (3*n) (n+n+n+3+1) 2
  refine ⟨3*(b*b),?_⟩
  intro k _ _ F hom nonzero sing
  let Z := (ternaryTangentPairs F).carrier
  have cz := Chart.complexity_carrier (ternaryTangentPairs_bounded hom)
  have dz := ternaryTangentPairs_dimension hn nonzero sing
  let S (j : Fin 3) := parametrizedImage Z (restoredPolynomials (k := k) j)
  have dim (j) : dimAtMost (S j) (3*n-1:ℕ) := by
    apply dimAtMost_of_affineDim_le
    apply (parametrizedImage_dimension Z _).trans
    have le := add_le_add_left (affineDim_le_of_dimAtMost dz) (2 : WithBot ℕ∞)
    have num : n+n+n-3+2 = 3*n-1 := by omega
    simpa only [← Nat.cast_ofNat (R := WithBot ℕ∞) (n := 2),← Nat.cast_add,num] using le
  choose p nz degree van using fun j ↦ bounded_equation_of_dim_lt (S j)
    (bound k Z _ cz (restoredPolynomials_degree (k := k) j)) (dim j) (by omega)
  refine ⟨∏ j, p j,Finset.prod_ne_zero_iff.mpr (fun j _ ↦ nz j),?_,?_⟩
  · exact (totalDegree_finsetProd ..).trans ((Finset.sum_le_sum fun j _ ↦ degree j).trans (by simp))
  intro A hit u hu
  by_contra notZero
  obtain ⟨j,hj⟩ : ∃ j, u j ≠ 0 := by by_contra! h; exact notZero (funext h)
  exact hit ((map_prod _ _ _).trans (Finset.prod_eq_zero (Finset.mem_univ j)
    (van j _ (markedSection_parametrized hom A u j hj hu))))

end DimensionGrowth
