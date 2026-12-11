/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarJacobianGraphs
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimensionTwoSpanRestriction
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Frobenius.InvariantTraceResidual
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.TransverseQuadricIrreducibility
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalPencil
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SubspaceDegree
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-! Projection of the singular locus from a point of a spanning component
in the classification for a spanning singular component. The affine coordinate along the projection centre is
recovered on each nonzero partial-derivative chart. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

/-- The cubic in coordinates with the singular centre at the first
coordinate point. The remaining coordinates are those of the image. -/
def innerProjectionForm (Q G : Poly k n) : Poly k (n+1) :=
  X 0 * rename Fin.succ Q + rename Fin.succ G

theorem innerProjectionForm_eval (Q G : Poly k n) (a : k) (x : Vec k n) :
    eval (Fin.cons a x) (innerProjectionForm Q G) = a * eval x Q + eval x G := by
  simp [innerProjectionForm, eval_rename, Function.comp_def]

private theorem headDerivative_rename (P : Poly k n) :
    pderiv 0 (rename Fin.succ P) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨i,_,eq⟩ := mem_vars_rename Fin.succ P h
  exact Fin.succ_ne_zero i eq

private theorem innerProjectionForm_headDerivative (Q G : Poly k n) :
    pderiv 0 (innerProjectionForm Q G) = rename Fin.succ Q := by
  simp [innerProjectionForm, Derivation.leibniz, headDerivative_rename, pderiv_X]

/-- All derivatives in the split coordinates, also on the centre line. -/
theorem innerProjectionForm_gradient (Q G : Poly k n) (a : k) (x : Vec k n) :
    gradientAt (innerProjectionForm Q G) (Fin.cons a x) =
      Fin.cons (eval x Q) (a • gradientAt Q x + gradientAt G x) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [gradientAt,innerProjectionForm_headDerivative,eval_rename,Function.comp_def]
  | succ i => simp [innerProjectionForm,gradientAt,Derivation.leibniz,pderiv_X,
      pderiv_rename (Fin.succ_injective n),eval_rename,Function.comp_def]

/-- Equations of the whole original singular cone, including all
fibres above the radical of the tangent quadric. -/
theorem innerProjectionForm_singular (Q G : Poly k n) (a : k) (x : Vec k n) :
    Fin.cons a x ∈ singularCone (innerProjectionForm Q G) ↔
      eval x Q = 0 ∧ eval x G = 0 ∧
        ∀ i, a * gradientAt Q x i + gradientAt G x i = 0 := by
  have head : eval (Fin.cons a x) (pderiv 0 (innerProjectionForm Q G)) = eval x Q := by
    exact congrFun (innerProjectionForm_gradient Q G a x) 0
  have tail (i : Fin n) : eval (Fin.cons a x) (pderiv i.succ (innerProjectionForm Q G)) =
      a * gradientAt Q x i + gradientAt G x i := by
    exact congrFun (innerProjectionForm_gradient Q G a x) i.succ
  constructor
  · intro h
    have q := head.symm.trans (h.2 0)
    exact ⟨q, by simpa only [innerProjectionForm_eval,q,mul_zero,zero_add] using h.1,
      fun i ↦ (tail i).symm.trans (h.2 _)⟩
  · rintro ⟨q,g,h⟩
    exact ⟨by rw [innerProjectionForm_eval,q,g,mul_zero,zero_add],
      fun i ↦ Fin.cases (head.trans q) (fun j ↦ (tail j).trans (h j)) i⟩

theorem innerProjection_pairCriterion (Q G : Poly k n) (x : Vec k n) :
    x ∈ singularCI ![Q,G] ↔ eval x Q = 0 ∧ eval x G = 0 ∧
      ∀ i j, gradientAt Q x i * gradientAt G x j =
        gradientAt Q x j * gradientAt G x i := by
  change ((∀ i, eval x ((![Q,G] : Fin 2 → Poly k n) i) = 0) ∧
    (jacobian ![Q,G] x).rank < 2) ↔ _
  rw [pairRank_minors]
  simp [Fin.forall_fin_succ, sub_eq_zero, and_assoc]

/-- Every original singular point projects to a singular point of the
pair, even on the radical. -/
theorem innerProjection_singularImage (Q G : Poly k n) :
    Fin.tail '' singularCone (innerProjectionForm Q G) ⊆ singularCI ![Q,G] := by
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨q,g,h⟩ := (innerProjectionForm_singular Q G (z 0) (Fin.tail z)).mp
    (by rwa [Fin.cons_self_tail])
  apply (innerProjection_pairCriterion ..).mpr
  refine ⟨q,g,fun i j ↦ ?_⟩
  linear_combination gradientAt Q (Fin.tail z) i * h j - gradientAt Q (Fin.tail z) j * h i

/-- On any chart where a partial derivative of the tangent quadric is
nonzero, the inverse has exactly one possible first coordinate. -/
theorem innerProjection_inverseChart (Q G : Poly k n) (x : Vec k n) (j : Fin n)
    (chart : gradientAt Q x j ≠ 0) (a : k) :
    Fin.cons a x ∈ singularCone (innerProjectionForm Q G) ↔
      x ∈ singularCI ![Q,G] ∧ a = -gradientAt G x j / gradientAt Q x j := by
  constructor
  · intro h
    refine ⟨innerProjection_singularImage Q G ⟨Fin.cons a x,h,Fin.tail_cons ..⟩,?_⟩
    apply (eq_div_iff chart).mpr
    exact eq_neg_of_add_eq_zero_left (((innerProjectionForm_singular Q G a x).mp h).2.2 j)
  · rintro ⟨h,rfl⟩
    obtain ⟨q,g,minor⟩ := (innerProjection_pairCriterion Q G x).mp h
    refine (innerProjectionForm_singular Q G _ x).mpr ⟨q,g,fun i ↦ ?_⟩
    field_simp
    linear_combination -(minor i j)

/-- If the singular cone upstairs has affine dimension at most
`n-3`, the Jacobian degeneracy locus of the two equations downstairs
has the same upper bound. This includes the radical of the quadric. -/
theorem innerProjection_singularDimension [Infinite k] {Q G : Poly k n}
    (quadric : Q.IsHomogeneous 2) (rank : 3 ≤ effective Q)
    (upstairs : dimAtMost (singularCone (innerProjectionForm Q G)) (n-3 : ℕ)) :
    dimAtMost (singularCI ![Q,G]) (n-3 : ℕ) := by
  let M := quadricHessian k n Q
  let R := M.mulVecLin.ker
  have radical : dimAtMost (R : Set (Vec k n)) (n-3 : ℕ) := by
    have eq := M.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_range_mulVecLin, finrank_fin_fun, show M.rank = effective Q from
      quadricHessian_rank_effective quadric] at eq
    apply dimAtMost_of_affineDim_le
    rw [subspace_affineDim]
    exact_mod_cast (show finrank k R ≤ n-3 by dsimp only [R]; omega)
  have projected := coordinateImage_dimAtMost upstairs (Fin.succ : Fin n → Fin (n+1))
  apply dimAtMost_subset _ (dimAtMost_union projected radical)
  intro x hx
  by_cases zero : gradientAt Q x = 0
  · right
    change M *ᵥ x = 0
    funext i
    have vanish := congrFun zero i
    change eval x (pderiv i Q) = 0 at vanish
    rw [(quadricHessian_spec quadric).2.1] at vanish
    simpa [linForm, M, Matrix.mulVec, dotProduct] using vanish
  · obtain ⟨j,hj⟩ : ∃ j, gradientAt Q x j ≠ 0 := by
      by_contra! all
      exact zero (funext all)
    let a := -gradientAt G x j / gradientAt Q x j
    exact Or.inl ⟨Fin.cons a x, (innerProjection_inverseChart Q G x j hj a).mpr ⟨hx,rfl⟩,
      Fin.tail_cons ..⟩

private def innerProjectionLift : Vec k n →ₗ[k] Vec k (n+1) :=
  LinearMap.pi (Fin.cons 0 (fun i ↦ LinearMap.proj i))

/-- At an actual singular coordinate point of a cubic, the tangent
quadric is its first polar restricted to the chosen complement. -/
theorem cubic_atSingularCentre_of_tame [Infinite k] [NeZero (2:k)] [NeZero (3:k)]
    {F : Poly k (n+1)} (hom : F.IsHomogeneous 3)
    (sing : Pi.single 0 1 ∈ singularCone F) :
    ∃ Q G : Poly k n, Q.IsHomogeneous 2 ∧ G.IsHomogeneous 3 ∧ F = innerProjectionForm Q G := by
  let e : Vec k (n+1) := Pi.single 0 1
  let L : Vec k n →ₗ[k] Vec k (n+1) := innerProjectionLift
  let Q := linearPullback L (polar F e)
  let G := linearPullback L F
  refine ⟨Q,G,homogeneous_linearPullback L (cubicPolar_homogeneous hom _),
    homogeneous_linearPullback L hom, MvPolynomial.funext fun z ↦ ?_⟩
  let x := Fin.tail z
  let a := z 0
  have coords : z = a • e + L x := by
    funext i
    cases i using Fin.cases <;> simp [a,e,x,L,innerProjectionLift,Fin.tail]
  have grad : gradientAt F e = 0 := funext sing.2
  have mixed : eval (a • e) (polar F (L x)) = 0 := by
    rw [(cubicPolar_homogeneous hom _).eval_smul, eval_polar_eq_dot_gradient, grad]
    simp [dot]
  have remaining : eval (L x) (polar F (a • e)) = a * eval (L x) (polar F e) := by
    rw [eval_polar_eq_dot_gradient, eval_polar_eq_dot_gradient]
    exact smul_dotProduct ..
  calc
    eval z F = eval (a • e + L x) F := congrArg (fun w ↦ eval w F) coords
    _ = a * eval (L x) (polar F e) + eval (L x) F := by
      rw [cubic_add_polars hom,hom.eval_smul,show eval e F = 0 from sing.1,mixed,remaining]
      ring
    _ = eval (Fin.cons a x) (innerProjectionForm Q G) := by
      rw [innerProjectionForm_eval,eval_linearPullback,eval_linearPullback]
    _ = eval z (innerProjectionForm Q G) := by rw [show Fin.cons a x = z from Fin.cons_self_tail z]

theorem cubic_atSingularCentre [CharZero k] {F : Poly k (n+1)} (hom : F.IsHomogeneous 3)
    (sing : Pi.single 0 1 ∈ singularCone F) :
    ∃ Q G : Poly k n, Q.IsHomogeneous 2 ∧ G.IsHomogeneous 3 ∧ F = innerProjectionForm Q G :=
  cubic_atSingularCentre_of_tame hom sing

/-- Dropping the first coordinate preserves the primeness of the
vanishing ideal and the spanning property in the target. -/
theorem innerProjection_imageGeometry {S : Set (Vec k (n+1))}
    (prime : (vanishingIdeal k S).IsPrime) (span : Submodule.span k S = ⊤) :
    (vanishingIdeal k (Fin.tail '' S)).IsPrime ∧ Submodule.span k (Fin.tail '' S) = ⊤ := by
  have eq : vanishingIdeal k (Fin.tail '' S) =
      (vanishingIdeal k S).comap (rename (R := k) Fin.succ).toRingHom := by
    ext f
    constructor
    · intro hf y hy
      exact (eval_rename ..).trans (hf _ ⟨y,hy,rfl⟩)
    · rintro hf _ ⟨y,hy,rfl⟩
      exact (eval_rename ..).symm.trans (hf y hy)
  let L : Vec k (n+1) →ₗ[k] Vec k n := LinearMap.pi (fun i ↦ LinearMap.proj i.succ)
  refine ⟨eq ▸ prime.comap _,?_⟩
  change Submodule.span k (L '' S) = ⊤
  rw [←Submodule.map_span,span,Submodule.map_top]
  apply LinearMap.range_eq_top.mpr
  exact fun x ↦ ⟨Fin.cons 0 x,by ext j; simp [L]⟩

/-- The tangent quadric of a vertex-free cubic at a point of a
spanning irreducible singular component has rank at least three.
The quadratic and cubic equations cut properly on the projection. -/
theorem innerProjection_equations [CharZero k] {F : Poly k (n+1)} {S : Set (Vec k (n+1))}
    (hom : F.IsHomogeneous 3) (irr : Irreducible F) (full : effective F = n+1)
    (prime : (vanishingIdeal k S).IsPrime) (span : Submodule.span k S = ⊤)
    (sing : S ⊆ singularCone F) (point : Pi.single 0 1 ∈ S) :
    ∃ Q G : Poly k n, Q.IsHomogeneous 2 ∧ G.IsHomogeneous 3 ∧ F = innerProjectionForm Q G ∧
      3 ≤ effective Q ∧ Irreducible Q ∧ IsRelPrime Q G := by
  obtain ⟨Q,G,q,g,rfl⟩ := cubic_atSingularCentre hom (sing point)
  have nz : Q ≠ 0 := by
    rintro rfl
    let L : Vec k (n+1) →ₗ[k] Vec k n := LinearMap.pi (fun i ↦ LinearMap.proj i.succ)
    have eq : innerProjectionForm 0 G = linearPullback L G := by
      apply MvPolynomial.funext
      intro z
      simp only [innerProjectionForm,map_zero,mul_zero,zero_add,eval_rename,eval_linearPullback]
      rfl
    have lower := effective_pullback_le L G
    rw [←eq,full] at lower
    omega
  obtain ⟨primeT,spanT⟩ := innerProjection_imageGeometry prime span
  let M := quadricHessian k n Q
  obtain ⟨sym,_,values⟩ := quadricHessian_spec q
  have nonzero : ∃ x, eval x Q ≠ 0 := by
    by_contra! all
    exact nz (MvPolynomial.funext fun x ↦ (all x).trans (map_zero _).symm)
  obtain ⟨x,hx⟩ := nonzero
  have rank : 3 ≤ effective Q := by
    rw [←quadricHessian_rank_effective q]
    apply spanningQuadric_matrixRank primeT spanT M sym _ ⟨x,(values x).trans_ne (mul_ne_zero (by norm_num) hx)⟩
    rintro _ ⟨z,hz,rfl⟩
    have on := ((innerProjectionForm_singular Q G (z 0) (Fin.tail z)).mp
      (by simpa only [Fin.cons_self_tail] using sing hz)).1
    rw [values,on,mul_zero]
  have qi := quadric_irreducible_of_effective q rank
  refine ⟨Q,G,q,g,rfl,rank,qi,qi.isRelPrime_iff_not_dvd.mpr ?_⟩
  rintro ⟨h,rfl⟩
  let R := rename (R := k) (Fin.succ : Fin n → Fin (n+1))
  have fac : innerProjectionForm Q (Q*h) = R Q * (X 0 + R h) := by
    simp only [innerProjectionForm,map_mul,R]
    ring
  rcases irr.isUnit_or_isUnit fac with unit | unit
  · have pos := (IsHomogeneous.rename_isHomogeneous (f := Fin.succ) q).totalDegree
      ((rename_injective _ (Fin.succ_injective n)).ne nz)
    have zero : (R Q).totalDegree = 0 := (isUnit_iff_totalDegree_of_isReduced.mp unit).2
    rw [show (R Q).totalDegree = 2 from pos] at zero
    omega
  · have const := totalDegree_eq_zero_iff_eq_C.mp (isUnit_iff_totalDegree_of_isReduced.mp unit).2
    have bad := congrArg (pderiv (R := k) (0 : Fin (n+1))) const
    simp [R,headDerivative_rename,pderiv_X] at bad

end DimensionGrowth
