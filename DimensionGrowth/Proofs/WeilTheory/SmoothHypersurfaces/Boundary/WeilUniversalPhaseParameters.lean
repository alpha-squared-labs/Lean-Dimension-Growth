/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.SmoothModels.WeilSmoothParameterOpen
public import DimensionGrowth.Proofs.Algebra.Polynomials.FactorSpecialization
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.BoundaryProjection

/-! The coefficient space, universal polynomial, and the two geometric
points used in Deligne's connected-family argument (Weil I, 8.10). -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.WeilDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev CoeffRing (k : Type) [CommRing k] (m d : ℕ) := MvPolynomial (AffineTerms m d) k

variable (k : Type) [Field k] (m d : ℕ)

def universalPhase : Poly (CoeffRing k m d) m :=
  affineFromCoefficients (fun a : AffineTerms m d ↦ X a)

def coefficients {K : Type} [Field K] [Algebra k K] (F : Poly K m) : CoeffRing k m d →ₐ[k] K :=
  aeval (fun a : AffineTerms m d ↦ F.coeff a.val)

theorem specialize_universalPhase {K : Type} [Field K] [Algebra k K] (F : Poly K m) (deg : F.totalDegree ≤ d) :
    map (coefficients k m d F).toRingHom (universalPhase k m d) = F := by
  rw [universalPhase,map_affineFromCoefficients]
  simpa [coefficients,Function.comp_def] using affineFromCoefficients_recover F deg

def parameterOpen : (Spec (.of (CoeffRing k (m+1) (d+1)))).Opens :=
  smoothFormOpen (homogeneousComponent (d+1) (universalPhase k (m+1) (d+1)))

theorem mem_parameterOpen_iff {K : Type} [Field K] [IsAlgClosed K] [Algebra k K]
    (F : Poly K (m+1)) (deg : F.totalDegree ≤ d+1) :
    Spec.map (CommRingCat.ofHom (coefficients k (m+1) (d+1) F).toRingHom) (IsLocalRing.closedPoint K) ∈
      parameterOpen k m d ↔ singularCone (homogeneousComponent (d+1) F) ⊆ {0} := by
  rw [parameterOpen,mem_smoothFormOpen_iff _ _ d (homogeneousComponent_mem ..),
    boundary_map_homogeneousComponent,specialize_universalPhase _ _ _ _ deg]

private theorem rationalParameterTest (F : Poly k (m+1)) (deg : F.totalDegree ≤ d+1) :
    Spec.map (CommRingCat.ofHom (coefficients k (m+1) (d+1) F).toRingHom) (IsLocalRing.closedPoint k) ∈
      parameterOpen k m d ↔ singularCone (geometric (homogeneousComponent (d+1) F)) ⊆ {0} := by
  let c := (coefficients k (m+1) (d+1) F).toRingHom
  let a := algebraMap k (Alg k)
  have pt : Spec.map (CommRingCat.ofHom a) (IsLocalRing.closedPoint (Alg k)) = IsLocalRing.closedPoint k :=
    Subsingleton.elim _ _
  have h := mem_smoothFormOpen_iff (a.comp c) _ d (homogeneousComponent_mem (d+1) (universalPhase k (m+1) (d+1)))
  rw [← MvPolynomial.map_map,boundary_map_homogeneousComponent,
      specialize_universalPhase k (m+1) (d+1) F deg] at h
  rw [← pt]
  exact h

/-- Rational parameters use smoothness after passage to the algebraic closure. -/
theorem rational_mem_parameterOpen_iff (F : Poly k (m+1)) (deg : F.totalDegree = d+1) :
    Spec.map (CommRingCat.ofHom (coefficients k (m+1) (d+1) F).toRingHom) (IsLocalRing.closedPoint k) ∈
      parameterOpen k m d ↔ singularCone (atInfinity F) ⊆ {0} := by
  simpa only [atInfinity,deg] using rationalParameterTest k m d F deg.le

def fermatForm : Poly k m := ∑ i, (X i)^(d+1)

theorem fermatForm_homogeneous : (fermatForm k m d).IsHomogeneous (d+1) := by
  apply IsHomogeneous.sum
  intro i _
  simpa using (isHomogeneous_X k i).pow (d+1)

theorem fermatForm_smooth (tame : ((d+1 : ℕ) : k) ≠ 0) :
    singularCone (fermatForm k m d) ⊆ {0} := by
  intro x hx
  apply _root_.funext
  intro j
  have der : pderiv j (fermatForm k m d) = (d+1 : ℕ) * (X j : Poly k m)^d := by
    classical
    simp [fermatForm,pderiv_X,Pi.single_apply,mul_ite]
  have eq := hx.2 j
  rw [der] at eq
  simp only [map_mul,map_natCast,map_pow,eval_X,mul_eq_zero] at eq
  exact eq_zero_of_pow_eq_zero (eq.resolve_left tame)

theorem fermat_mem_parameterOpen (tame : ((d+1 : ℕ) : k) ≠ 0) :
    Spec.map (CommRingCat.ofHom (coefficients k (m+1) (d+1) (fermatForm k (m+1) d)).toRingHom)
      (IsLocalRing.closedPoint k) ∈ parameterOpen k m d := by
  rw [rationalParameterTest _ _ _ _ (fermatForm_homogeneous k (m+1) d).totalDegree_le,
    homogeneousComponent_eq_self (fermatForm_homogeneous k (m+1) d)]
  have form : geometric (fermatForm k (m+1) d) = fermatForm (Alg k) (m+1) d := by simp [geometric,fermatForm]
  rw [form]
  apply fermatForm_smooth
  simpa only [map_natCast,map_zero] using (((algebraMap k (Alg k)).injective.ne tame : algebraMap k (Alg k) ((d+1 : ℕ) : k) ≠ algebraMap k (Alg k) 0))

/-- The entire discriminant open is irreducible, including over the
algebraic closure, and contains the Fermat parameter. -/
theorem parameterOpen_irreducible (tame : ((d+1 : ℕ) : k) ≠ 0) :
    IrreducibleSpace (parameterOpen k m d).toScheme where
  toPreirreducibleSpace := by
    let : IrreducibleSpace (Spec (.of (CoeffRing k (m+1) (d+1)))) :=
      inferInstanceAs (IrreducibleSpace (PrimeSpectrum (CoeffRing k (m+1) (d+1))))
    exact (parameterOpen k m d).ι.isOpenEmbedding.preirreducibleSpace
  toNonempty := ⟨⟨_,fermat_mem_parameterOpen k m d tame⟩⟩

end DimensionGrowth.WeilDeformation
