/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveModel
public import DimensionGrowth.Statements.Cubics
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicHyperplaneGauss
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.FrameSectionPoints
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCodimension
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.IndependentSmallCubicBases
import Mathlib.Algebra.MvPolynomial.Funext

/-! A double plane in a hyperplane section forces singular codimension at
most two. In particular a double conic line dividing the restricted residual
twice is covered at every original coefficient and vertex height. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- The hyperplane and both linear forms are allowed over the algebraic closure. -/
@[expose] def geometricDoublePlaneSection {K : Type} [Field K] {n : ℕ} (F : Poly K n) : Prop :=
  ∃ (H : Submodule (Alg K) (Vec (Alg K) n)) (l m : Module.Dual (Alg K) (Vec (Alg K) n)),
    finrank (Alg K) H+1=n ∧ ∀ x∈H,eval x (geometric F)=(l x)^2*m x

theorem geometricDoublePlaneSection_codimension {K : Type} [Field K] [CharZero K] {n : ℕ}
    {F : Poly K n} (geo : geoForm 3 F) (shape : geometricDoublePlaneSection F) :
    singularCodim F 1 ∨ singularCodim F 2 := by
  classical
  obtain ⟨c,pos,e,dim,amt⟩ := cubic_singularCodim_exists geo
  obtain ⟨H,l,m,dh,on⟩ := shape
  let k := Alg K
  let b := finBasis k H
  let J := frameEmbedding b
  let L := l.comp J
  let D := m.comp J
  let P := linearPullback J (geometric F)
  have atH (x) : J x∈H := (b.equivFun.symm x).property
  have factor : P=(functionalPolynomial L)^2*functionalPolynomial D := by
    apply MvPolynomial.funext
    intro x
    rw [show P=linearPullback J (geometric F) from rfl,eval_linearPullback,on _ (atH x)]
    simp only [map_mul,map_pow,eval_functionalPolynomial]
    rfl
  have included : (L.ker : Set _)⊆singularCone P := by
    intro x hx
    have root : eval x (functionalPolynomial L)=0 := (eval_functionalPolynomial L x).trans hx
    simp [singularCone,factor,root,pow_two]
  have sz := cubicHyperplane_singularBound (geo.1.map _) (dimAtMost_of_affineDim_le _ dim.le)
    J (frameEmbedding_injective b) dh
  have low := (affineDim_mono included).trans (affineDim_le_of_dimAtMost sz)
  rw [subspace_affineDim] at low
  have lrank : finrank k L.ker≤e+1 := by exact_mod_cast low
  have img : finrank k L.range≤1 := L.range.finrank_le.trans_eq (finrank_self k)
  have rank := L.finrank_range_add_finrank_ker
  rw [finrank_fin_fun] at rank
  change finrank k L.range+finrank k L.ker=finrank k H at rank
  change finrank k H+1=n at dh
  have cp : c=1 ∨ c=2 := by omega
  rcases cp with rfl|rfl
  · exact Or.inl ⟨e,dim,amt⟩
  · exact Or.inr ⟨e,dim,amt⟩

/-- The singular-codimension-two and nonnormal estimates count every cubic admitting a geometric
hyperplane section with a double linear component. -/
theorem geometricDoublePlaneSection_count (two : Claim.codimensionTwo)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 4≤n) :
    withEpsilon K n (fun F _ ↦ geometricDoublePlaneSection F) := by
  apply ((nonnormalOrPlaneCubicBase_proved K n).union (two K n)).monoFamily
  intro F _ geo shape
  rcases geometricDoublePlaneSection_codimension geo shape with h|h
  · exact Or.inl ⟨by omega,Or.inl h⟩
  · exact Or.inr h

private theorem rankOne_square {k : Type} [Field k] {n : ℕ} (A : Mat k n) (sym : A.IsSymm) (rank : A.rank=1) :
    ∃ (l : Module.Dual k (Vec k n)) (c : k),∀ z,quad A z=(l z)^2*c := by
  classical
  let B := finBasisOfFinrankEq k A.mulVecLin.range (by rw [finrank_range_mulVecLin,rank])
  let L := B.equivFun.toLinearMap.comp A.mulVecLin.rangeRestrict
  let l := (LinearMap.proj 0 : Vec k 1 →ₗ[k] k).comp L
  let u : Vec k n := (B 0).val
  have axis (z : Vec k n) : A*ᵥz=l z • u := by
    have eq : B.equivFun (A.mulVecLin.rangeRestrict z)=l z • B.equivFun (B 0) := by
      funext i
      rw [Subsingleton.elim i 0]
      simp [l,L]
    have rep : A.mulVecLin.rangeRestrict z=l z • B 0 := B.equivFun.injective (by rw [map_smul];exact eq)
    exact congrArg Subtype.val rep
  obtain ⟨w,hw⟩ := (B 0).property
  change A*ᵥw=u at hw
  refine ⟨l,w ⬝ᵥ u,fun z ↦ ?_⟩
  change z ⬝ᵥ A*ᵥz=_
  rw [axis,dotProduct_smul,←hw,sym.dotProduct_mulVec_comm (x:=z) (y:=w),axis,dotProduct_smul,hw]
  simp only [smul_eq_mul]
  ring

/-- Only the residual on the marked plane is prescribed. All terms with
a factor of the plane coordinate, all extra vertices, and all geometric
changes of coordinates are allowed. -/
@[expose] def planeConicFiveDoubleLineResidual {K : Type} [Field K] {n : ℕ} (F : Poly K n) : Prop :=
  ∃ (A : Mat (Alg K) 3) (G : Poly (Alg K) 4) (d : Module.Dual (Alg K) (Vec (Alg K) 3)),
    A.IsSymm ∧ A.rank=1 ∧ (∀ z,eval (Fin.cons 0 z) G=(d z)*quad A z) ∧
    presents (geometric F) (fun p : Vec (Alg K) 5 × Vec (Alg K) 4 ↦ dot p.1 (planeConicFiveValues A p.2)+eval p.2 G)

theorem planeConicFiveDoubleLineResidual_doublePlane {K : Type} [Field K] {n : ℕ}
    {F : Poly K n} (shape : planeConicFiveDoubleLineResidual F) : geometricDoublePlaneSection F := by
  classical
  obtain ⟨A,G,d,sym,rank,res,L,sur,form⟩ := shape
  obtain ⟨l,c,square⟩ := rankOne_square A sym rank
  let k := Alg K
  let N := (LinearMap.snd k (Vec k 5) (Vec k 4)).comp L
  let h := (LinearMap.proj 0 : Vec k 4 →ₗ[k] k).comp N
  let T := (LinearMap.funLeft k k (@Fin.succ 3)).comp N
  let a := (LinearMap.proj 0 : Vec k 5 →ₗ[k] k).comp ((LinearMap.fst k _ _).comp L)
  have nz : h≠0 := by
    obtain ⟨x,hx⟩ := sur (0,Pi.single 0 1)
    intro eq
    have val := DFunLike.congr_fun eq x
    change (L x).2 0=0 at val
    simp [hx] at val
  refine ⟨h.ker,l.comp T,c • (a+d.comp T),by simpa using Module.Dual.finrank_ker_add_one_of_ne_zero nz,?_⟩
  intro x hx
  have zero : (L x).2 0=0 := hx
  have tail : Fin.cons 0 (Fin.tail (L x).2)=(L x).2 := by rw [←zero];exact Fin.cons_self_tail _
  rw [form]
  change dot (L x).1 (planeConicFiveValues A (L x).2)+eval (L x).2 G=_
  rw [show eval (L x).2 G= _ from (congrArg (fun z ↦ eval z G) tail).symm.trans (res _)]
  change _=(l (Fin.tail (L x).2))^2*(c*((L x).1 0+d (Fin.tail (L x).2)))
  simp [planeConicFiveValues,dot,Fin.sum_univ_succ,zero,square]
  ring

theorem planeConicFiveDoubleLineResidual_count (two : Claim.codimensionTwo)
    (K : Type) [Field K] [NumberField K] (n : ℕ) : withEpsilon K n (fun F _ ↦ planeConicFiveDoubleLineResidual F) := by
  by_cases hn : 4≤n
  · exact (geometricDoublePlaneSection_count two K n hn).monoFamily fun _ _ _ h ↦ planeConicFiveDoubleLineResidual_doublePlane h
  intro ε _
  refine ⟨1,one_pos,?_⟩
  rintro F _ B _ ⟨_,_,_,_,_,_,L,sur,_⟩
  have size := L.finrank_range_le
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_prod,finrank_fin_fun,finrank_fin_fun,finrank_fin_fun] at size
  omega

end DimensionGrowth
