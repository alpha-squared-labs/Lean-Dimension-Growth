/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineBinarySlopeCoordinates
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineBinarySlopePullback
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineBinaryDoubleSections
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.FrameSectionPoints
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.QuotientSingularComponents
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.Algebra.MvPolynomial.Funext

/-! Pull a fixed source direction back to its original rational hyperplane.
Its eleven-dimensional parametrization surjects onto the six coordinates
consisting of one heavy normal, the scalar, and four middle variables. -/

@[expose] public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

def nineBinaryLight {k : Type} [Field k] (σ : Equiv.Perm (Fin 9)) : Vec k 9 →ₗ[k] Vec k 2 :=
  LinearMap.pi (fun j : Fin 2 ↦ LinearMap.proj (σ (j.castAdd 7)))

def nineBinaryMiddle {k : Type} [Field k] (σ : Equiv.Perm (Fin 9)) : Vec k 9 →ₗ[k] Vec k 4 :=
  LinearMap.pi (fun j : Fin 4 ↦ LinearMap.proj (σ ((Fin.natAdd 2 j).castAdd 3)))

def nineBinaryHeavy {k : Type} [Field k] (σ : Equiv.Perm (Fin 9)) : Vec k 9 →ₗ[k] Vec k 3 :=
  LinearMap.pi (fun j : Fin 3 ↦ LinearMap.proj (σ (Fin.natAdd 6 j)))

private theorem extract {k : Type} [Field k] (σ : Equiv.Perm (Fin 9)) (t : Vec k 2) (m : Vec k 4) (h : Vec k 3) :
    let x := nineBinaryCoordinates σ t m h
    nineBinaryLight σ x=t ∧ nineBinaryMiddle σ x=m ∧ nineBinaryHeavy σ x=h := by
  refine ⟨funext (fun j ↦ ?_),funext (fun j ↦ ?_),funext (fun j ↦ ?_)⟩
  · change (Fin.append (Fin.append t m) h) (σ.symm (σ ((j.castAdd 4).castAdd 3)))=t j
    simp
  · simp [nineBinaryMiddle,nineBinaryCoordinates]
  · simp [nineBinaryHeavy,nineBinaryCoordinates]

private theorem reassemble {k : Type} [Field k] (σ : Equiv.Perm (Fin 9)) (x : Vec k 9) :
    nineBinaryCoordinates σ (nineBinaryLight σ x) (nineBinaryMiddle σ x) (nineBinaryHeavy σ x)=x := by
  funext j
  obtain ⟨i,rfl⟩ := σ.surjective j
  cases i using Fin.addCases (m:=6) (n:=3) with
  | right i => simp [nineBinaryCoordinates,nineBinaryHeavy]
  | left i => cases i using Fin.addCases (m:=2) (n:=4) with
    | left i => simp [nineBinaryCoordinates,nineBinaryLight]; rfl
    | right i => simp [nineBinaryCoordinates,nineBinaryMiddle]

def nineBinarySlopeSpace {k : Type} [Field k] (L : Vec k 12 →ₗ[k] Vec k 9) (σ : Equiv.Perm (Fin 9))
    (t : Vec k 2) : Submodule k (Vec k 12) := (k ∙ t).comap ((nineBinaryLight σ).comp L)

/-- Each actual binary direction defines a hyperplane in the twelve
original coordinates, with no coefficient bound on the quotient map. -/
theorem nineBinarySlopeSpace_finrank {k : Type} [Field k] (L : Vec k 12 →ₗ[k] Vec k 9)
    (onto : Function.Surjective L) (σ : Equiv.Perm (Fin 9)) {t : Vec k 2} (nt : t≠0) :
    finrank k (nineBinarySlopeSpace L σ t)=11 := by
  let D := (nineBinaryLight σ).comp L
  have sur : Function.Surjective D := by
    intro y
    obtain ⟨x,hx⟩ := onto (nineBinaryCoordinates σ y 0 0)
    exact ⟨x,(congrArg (nineBinaryLight σ) hx).trans (extract σ y 0 0).1⟩
  have total := D.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at total
  have v := quotientComap_finrank D sur (k ∙ t)
  rw [finrank_span_singleton nt] at v
  change finrank k ((k ∙ t).comap D)=11
  omega

/-- The original hyperplane in an arbitrary ground-field basis surjects
onto the six essential section coordinates. The first coordinate is the
heavy normal and the second is the scalar along the selected light line. -/
theorem nineBinarySlopeSpace_coordinates {k : Type} [Field k] (L : Vec k 12 →ₗ[k] Vec k 9)
    (onto : Function.Surjective L) (σ : Equiv.Perm (Fin 9)) (t : Vec k 2) (nt : t≠0)
    (normal : Vec k 3) (nn : normal≠0) (b : Basis (Fin 11) k (nineBinarySlopeSpace L σ t)) :
    ∃ E : Vec k 11 →ₗ[k] Vec k 6, Function.Surjective E ∧ ∀ x,
      let y := L (frameEmbedding b x)
      nineBinaryLight σ y=(E x 1) • t ∧ nineBinaryMiddle σ y=Fin.tail (Fin.tail (E x)) ∧
        normal ⬝ᵥ nineBinaryHeavy σ y=E x 0 := by
  classical
  obtain ⟨j,nj⟩ := Function.ne_iff.mp nt
  change t j≠0 at nj
  let C := L.comp (frameEmbedding b)
  let r : Module.Dual k (Vec k 2) := (t j)⁻¹ • LinearMap.proj j
  have unit : r t=1 := inv_mul_cancel₀ nj
  let a := (r.comp (nineBinaryLight σ)).comp C
  let M := (nineBinaryMiddle σ).comp C
  let H := (nineBinaryHeavy σ).comp C
  let h := (dotProductEquiv k _ normal).comp H
  let E : Vec k 11 →ₗ[k] Vec k 6 := LinearMap.pi (Fin.cons h (Fin.cons a (fun i : Fin 4 ↦ (LinearMap.proj i).comp M)))
  have coord (x : Vec k 11) : E x=Fin.cons (h x) (Fin.cons (a x) (M x)) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases <;> rfl
  have on (x : Vec k 11) : nineBinaryLight σ (C x)=(a x) • t := by
    have inside : nineBinaryLight σ (C x)∈k ∙ t := (b.equivFun.symm x).property
    obtain ⟨c,sc⟩ := Submodule.mem_span_singleton.mp inside
    change nineBinaryLight σ (C x)=r (nineBinaryLight σ (C x)) • t
    rw [← sc,map_smul,unit,smul_eq_mul,mul_one]
  have sur (z : Vec k 6) : ∃ x,E x=z := by
    have ontoNormal := LinearMap.surjective_iff_ne_zero.mpr ((dotProductEquiv k _).map_ne_zero_iff.mpr nn)
    obtain ⟨v,hv⟩ := ontoNormal (z 0)
    let m := Fin.tail (Fin.tail z)
    obtain ⟨y,hy⟩ := onto (nineBinaryCoordinates σ (z 1 • t) m v)
    have ex := extract σ (z 1 • t) m v
    have iy : y∈nineBinarySlopeSpace L σ t := by
      change nineBinaryLight σ (L y)∈k ∙ t
      rw [hy,ex.1]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self t)
    let x := b.equivFun ⟨y,iy⟩
    have yx : C x=nineBinaryCoordinates σ (z 1 • t) m v := by simpa [C,frameEmbedding,x] using hy
    have v₀ : h x=z 0 := by change (dotProductEquiv k _ normal) (nineBinaryHeavy σ (C x))=z 0; rw [yx,ex.2.2,hv]
    have v₁ : a x=z 1 := by change r (nineBinaryLight σ (C x))=z 1; rw [yx,ex.1,map_smul,unit,smul_eq_mul,mul_one]
    have vm : M x=m := by change nineBinaryMiddle σ (C x)=m; rw [yx,ex.2.1]
    refine ⟨x,?_⟩
    rw [coord,v₀,v₁,vm]
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases <;> rfl
  refine ⟨E,sur,?_⟩
  intro x
  rw [coord]
  exact ⟨on x,rfl,rfl⟩

/-- Every original slope hyperplane has the indicated six-coordinate
normal form in every ground-field basis. Its radial cubic is chosen
once for that direction, independently of the basis. -/
theorem nineBinary_originalSlopeEquation {k : Type} [Field k] [CharZero k]
    {F : Poly k 12} {G : Poly k 9} (L : Vec k 12 →ₗ[k] Vec k 9) (onto : Function.Surjective L)
    (original : ∀ x,eval x F=eval (L x) G) (hom : G.IsHomogeneous 3) (rank : effective G=9)
    {w : Vec ℝ 9} (weights : normalWeights G w) (σ : Equiv.Perm (Fin 9))
    (high : ∀ i : Fin 3,1/2<w (σ (Fin.natAdd 6 i))) (binary : nineBinaryHeavyPartials G σ)
    (t : Vec k 2) (nt : t≠0) : ∃ P : Poly k 5, P.IsHomogeneous 3 ∧
      ∀ b : Basis (Fin 11) k (nineBinarySlopeSpace L σ t),∃ E : Vec k 11 →ₗ[k] Vec k 6,
        Function.Surjective E ∧ (∀ x,nineBinaryLight σ (L (frameEmbedding b x))=E x 1 • t) ∧
        linearPullback (frameEmbedding b) F=linearPullback E (binarySlopeForm 0 2 P) := by
  obtain ⟨normal,P,nn,hP,form⟩ := nineBinaryHeavyPartials_slopeEquation hom rank weights σ high binary t nt
  refine ⟨P,hP,?_⟩
  intro b
  obtain ⟨E,sur,coords⟩ := nineBinarySlopeSpace_coordinates L onto σ t nt normal nn b
  refine ⟨E,sur,fun x ↦ (coords x).1,MvPolynomial.funext (fun x ↦ ?_)⟩
  let y := L (frameEmbedding b x)
  obtain ⟨light,mid,head⟩ := coords x
  have id := reassemble σ y
  change nineBinaryLight σ y=E x 1 • t at light
  change nineBinaryMiddle σ y=Fin.tail (Fin.tail (E x)) at mid
  change normal ⬝ᵥ nineBinaryHeavy σ y=E x 0 at head
  rw [light] at id
  have atSlope := form (E x 1) (nineBinaryMiddle σ y) (nineBinaryHeavy σ y)
  rw [id,head,mid] at atSlope
  have tail : Fin.cons (E x 1) (Fin.tail (Fin.tail (E x)))=Fin.tail (E x) := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [tail] at atSlope
  rw [eval_linearPullback,original,eval_linearPullback]
  exact atSlope.trans (by simp [binarySlopeForm,eval_rename]; rfl)

/-- The non-doubled alternatives in the actual original hyperplane are
geometrically integral residuals in eleven variables. Outside the radial
base their zero sets contain every point of the original cubic section. -/
theorem nineBinary_originalRegularResidual {k : Type} [Field k] {F : Poly k 12} {P : Poly k 5}
    {U : Submodule k (Vec k 12)} (b : Basis (Fin 11) k U) (E : Vec k 11 →ₗ[k] Vec k 6)
    (sur : Function.Surjective E) (hP : P.IsHomogeneous 3) (simple : ¬X (0:Fin 5)^2∣P)
    (eq : linearPullback (frameEmbedding b) F=linearPullback E (binarySlopeForm 0 2 P)) :
    ∃ (r : ℕ) (R : Poly k 11),(r=2 ∨ r=3) ∧ geoForm r R ∧ ∀ x,E x 1≠0 →
      eval (frameEmbedding b x) F=0 → eval x R=0 := by
  rcases binarySlopeForm_cubicOrQuadric 0 hP simple with g|⟨Q,g,factor⟩
  · refine ⟨3,linearPullback E (binarySlopeForm 0 2 P),Or.inr rfl,surjectivePullback_geoForm E sur g,?_⟩
    intro x _ hx
    rw [← eq,eval_linearPullback,hx]
  · refine ⟨2,linearPullback E Q,Or.inl rfl,surjectivePullback_geoForm E sur g,?_⟩
    intro x openScalar hx
    have both := congrArg (eval x) eq
    rw [eval_linearPullback,hx,eval_linearPullback,factor,map_mul,eval_X] at both
    rw [eval_linearPullback]
    exact (mul_eq_zero.mp both.symm).resolve_left openScalar

end DimensionGrowth
