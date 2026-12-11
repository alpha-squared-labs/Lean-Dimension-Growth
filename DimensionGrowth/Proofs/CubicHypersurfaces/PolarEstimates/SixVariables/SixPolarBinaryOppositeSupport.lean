/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryOppositeRows
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeSixNonopposite
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! A uniform codimension-two support for the opposite scalar transform
in the ternary displacement and five coefficient frequencies. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixPolarBinaryModel
variable {k : Type} [Field k]

private theorem oppositeSupport_polynomials (N : NormalForms k 3 5) :
    ∃ F : Fin (3+5) → Poly k (3+3),(∀ i,(F i).totalDegree≤2) ∧ ∀ (p t : Vec k 3),
      (fun i ↦ eval (Fin.append p t) (F i))=Fin.append p ((jacobian N.outputs p).mulVecLin t) := by
  let A (i : Fin 3) : Poly k (3+3) := X (i.castAdd 3)
  let B (i : Fin 5) : Poly k (3+3) := ∑ j : Fin 3,(rename (Fin.castAdd 3 : Fin 3 → Fin 6) (pderiv j (N.outputs i)))*X (j.natAdd 3)
  refine ⟨Fin.append A B,?_,fun p t ↦ ?_⟩
  · intro i
    cases i using Fin.addCases with
    | left j => rw [Fin.append_left];simp [A]
    | right j =>
      rw [Fin.append_right]
      apply IsHomogeneous.totalDegree_le (n:=2)
      apply IsHomogeneous.sum
      intro l _
      exact ((show (pderiv l (N.outputs j)).IsHomogeneous 1 from (N.quadratic j).pderiv).rename_isHomogeneous).mul (isHomogeneous_X k _)
  have head : Fin.append p t ∘ (Fin.castAdd 3 : Fin 3 → Fin 6)=p := funext (Fin.append_left p t)
  funext i
  cases i using Fin.addCases with
  | left j => simp only [Fin.append_left,A,MvPolynomial.eval_X]
  | right j =>
    simp only [Fin.append_right,B,map_sum,map_mul,MvPolynomial.eval_rename,head,MvPolynomial.eval_X]
    rfl

/-- The exceptional set is fixed independently of the character and the
remaining twelve parameters. On the complete open L(p) ≠ 0 the one
nonzero row has exponent six and support of codimension at least two. -/
theorem oppositeTransform_factor_support :
    ∃ B,∀ (k : Type) [Field k] [Fintype k] (M : SixPolarBinaryModel k), ringChar k≠2 →
      ∃ S : Set (Vec (Alg k) (3+5)),complexity S B ∧ codimAtLeast S 2 ∧
        ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ (p l : Vec k 3) (v d : Vec k 5) (h w : Vec k 2),
          (¬geomGrid S (Fin.append p v) → M.oppositeTransform ψ p l v d h w=0) ∧
          (M.factor p≠0 → ‖M.oppositeTransform ψ p l v d h w‖≤(residueSize k)^6) := by
  obtain ⟨B,bound⟩ := parametrizedImage_complexity 3 3 8 4 2
  refine ⟨B,?_⟩
  intro k _ _ M odd
  letI : NeZero (2:k) := ⟨Ring.two_ne_zero odd⟩
  let K := Alg k
  let ι := algebraMap k K
  obtain ⟨F,deg,values⟩ := oppositeSupport_polynomials M.ternary
  let S := parametrizedImage (Set.univ : Set (Vec K 3)) (fun i ↦ geometric (F i))
  have all : complexity (Set.univ : Set (Vec K 3)) 4 := by
    let H : Chart K 3 := ⟨[],[]⟩
    exact ⟨by decide,[H],by simp,by simp [H,Chart.bounded],by simp [H,Chart.carrier]⟩
  have cod : codimAtLeast S 2 := by
    refine Or.inr ⟨by decide,?_⟩
    apply (parametrizedImage_dimension _ _).trans
    rw [affineDim_univ]
    norm_num
  refine ⟨S,bound K _ _ all (fun i ↦ by simpa only [geometric,totalDegree,support_map_of_injective _ (algebraMap k (Alg k)).injective] using deg i),cod,?_⟩
  intro ψ nt p l v d h w
  refine ⟨fun off ↦ M.oppositeTransform_eq_zero_of_outside ψ p l v d h w (fun hv ↦ off ?_),fun reg ↦
    (M.oppositeTransform_factor_rows ψ nt odd p l v d h w reg).1⟩
  obtain ⟨x,rfl⟩ := hv
  let y := Fin.append p x
  refine ⟨extendVec ι p,Set.mem_univ _,extendVec ι x,?_⟩
  have pack : Fin.append (extendVec ι p) (extendVec ι x)=extendVec ι y := by
    funext i
    cases i using Fin.addCases <;> simp [extendVec,y,-Fin.natAdd_eq_addNat]
  funext i
  rw [pack]
  exact (MvPolynomial.map_eval ι y (F i)).symm.trans (congrArg ι (congrFun (values p x) i))

/-- In the original twenty displacement and frequency coordinates, the
whole open part of the opposite sum satisfies the sixth-scale budget. -/
theorem scalarPiece_opposite_factor_rows :
    ∃ B,∀ (k : Type) [Field k] [Fintype k] (M : SixPolarBinaryModel k) (F : Poly k 10)
      (e : Vec k 10 ≃ₗ[k] (Vec k 5 × Vec k (2+3))),
      (∀ a w x,eval (e.symm (a,Fin.append w x)) F=dot a (M.ternary.mapValue x)+M.tailValue w x) →
      ringChar k≠2 → ∃ S : Set (Vec (Alg k) 20),complexity S B ∧ codimAtLeast S 2 ∧
        ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ h l : Vec k 10,
          let Z := scalarPiece ψ F {y | M.ternary.mapValue (back (m:=2) (e y).2)≠0} (fun _ _ b r ↦ r≠0 ∧ b= -r) h l
          (¬geomGrid S (Fin.append h l) → Z=0) ∧ (M.factor (back (e h).2)≠0 → ‖Z‖≤(residueSize k)^6) := by
  obtain ⟨B,bound⟩ := oppositeTransform_factor_support
  refine ⟨20+B,?_⟩
  intro k _ _ M F e form odd
  obtain ⟨S,cx,cod,rows⟩ := bound k M odd
  obtain ⟨A,sur,read⟩ := normalPair_parameterProjection e
  let tail := LinearMap.funLeft k k (Fin.natAdd 2 : Fin 8 → Fin 10)
  let T := tail.comp A
  let U := (T.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
  have onto : Function.Surjective T :=
    (LinearMap.funLeft_surjective_of_injective k k _ (Fin.natAdd_injective 8 2)).comp sur
  have vals (h l : Vec k 10) : T (Fin.append h l)=Fin.append (back (m:=2) (e h).2) (normalCovector e l) := by
    change tail (A (Fin.append h l))=_
    rw [read,show front (Fin.append h l)=h from funext (Fin.append_left h l),
      show back (Fin.append h l)=l from funext (Fin.append_right h l)]
    funext i
    fin_cases i <;> rfl
  refine ⟨U ⁻¹' S,complexity_linearPullback U cx,codimAtLeast_surjectivePreimage U (geometricQuotient_surjective T onto) cod,?_⟩
  intro ψ nt h l
  dsimp only
  rw [M.scalarPiece_opposite F e form ψ nt h l]
  have eq := rows ψ nt (back (e h).2) (back (tangentCovector e l)) (normalCovector e l) (e h).1
    (front (e h).2) (front (tangentCovector e l))
  refine ⟨fun outside ↦ eq.1 (fun hit ↦ outside ?_),eq.2⟩
  change U (extendVec (algebraMap k (Alg k)) (Fin.append h l))∈S
  rw [show U (extendVec (algebraMap k (Alg k)) (Fin.append h l))=_ from geometricQuotient_extendVec T _,vals]
  exact hit


end DimensionGrowth.SixPolarBinaryModel
