/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveMinimalSection
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.RestrictedHessianRankExtension
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryOutputFrame
import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.SharedRootCubeHeight
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
import Mathlib.Algebra.MvPolynomial.Funext

/-! The restricted polar radical of a rank-two marked conic is a
codimension-three ground space carrying a cubic on a one-dimensional quotient. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

/-- Base extension commutes with taking the radical of a restriction. -/
theorem restrictedMatrixRadical_baseSpace {K : Type} [Field K] {n : ℕ} (Q : Mat K n) (H : Submodule K (Vec K n)) :
    baseSpace (restrictedMatrixRadical Q H)=restrictedMatrixRadical (Q.map (algebraMap K (Alg K))) (baseSpace H) := by
  let φ := algebraMap K (Alg K)
  let e := extendVec (n:=n) φ
  apply Submodule.eq_of_le_of_finrank_eq _ ((baseSpace_finrank _).trans (restrictedMatrixRadical_finrank_baseChange Q H))
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨xh,van⟩ := (mem_restrictedMatrixRadical Q H x).mp hx
  apply (mem_restrictedMatrixRadical ..).mpr
  refine ⟨Submodule.subset_span ⟨x,xh,rfl⟩,?_⟩
  let g := dotProductEquiv (Alg K) (Fin n) ((Q.map φ)*ᵥ e x)
  have low : baseSpace H≤g.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    change ((Q.map φ)*ᵥe x) ⬝ᵥe y=0
    rw [dotProduct_comm,←show e (Q*ᵥx)=(Q.map φ)*ᵥe x from funext (φ.map_mulVec Q x),
      ←show φ (y ⬝ᵥ Q*ᵥx)=e y ⬝ᵥ e (Q*ᵥx) from φ.map_dotProduct ..]
    exact (congrArg φ (van y hy)).trans φ.map_zero
  exact fun y hy ↦ (dotProduct_comm _ _).trans (low hy)

private theorem conicPolar_radical_iff {k : Type} [Field k] [CharZero k] {n : ℕ}
    (F : Poly k n) (hom : F.IsHomogeneous 3) (A : Mat k 3) (sym : A.IsSymm) (G : Poly k 4) (cubic : G.IsHomogeneous 3)
    (L : Vec k n →ₗ[k] Vec k 5 × Vec k 4) (sur : Function.Surjective L)
    (form : ∀ x,eval x F=dot (L x).1 (planeConicFiveValues A (L x).2)+eval (L x).2 G)
    (H : Submodule k (Vec k n)) (cut : ∀ x,x∈H ↔ (L x).2 0=0)
    (v : Vec k n) (vn : (L v).2=0) (bn : (L v).1 0≠0) (y : Vec k n) :
    y∈restrictedMatrixRadical (hessian F v) H ↔ y∈H ∧ A*ᵥFin.tail (L y).2=0 := by
  let N := ((LinearMap.funLeft k k (@Fin.succ 3)).comp ((LinearMap.snd k _ _).comp L)).toMatrix'
  have nz (x : Vec k n) : N*ᵥx=Fin.tail (L x).2 := LinearMap.toMatrix'_mulVec _ x
  let b := (L v).1 0
  let T := hessian F v
  have diag (x) (hx : x∈H) : x ⬝ᵥ T*ᵥx=(2*b)*((N*ᵥx) ⬝ᵥ A*ᵥ(N*ᵥx)) := by
    rw [nz]
    have qs := (quadricHessian_spec (cubicPolar_homogeneous hom v)).2.2 x
    change quad (quadricHessian k n (polar F v)) x=2*eval x (polar F v) at qs
    rw [show quadricHessian k n (polar F v)=T from cubicHessianMap_apply hom v,
      (planeConicFive_kernelPolar F hom A G cubic L form v vn).2] at qs
    change x ⬝ᵥ T*ᵥx=2*dot (L v).1 (planeConicFiveValues A (L x).2) at qs
    rw [qs]
    simp [planeConicFiveValues,(cut x).mp hx,dot,dotProduct,Fin.sum_univ_succ,quad,b]
    ring
  have pair := polarize_restricted_quadratic T (hessian_isSymm F v) H N A sym (2*b) diag
  rw [mem_restrictedMatrixRadical]
  constructor
  · rintro ⟨yh,kill⟩
    refine ⟨yh,?_⟩
    funext j
    obtain ⟨x,hx⟩ := sur (0,Fin.cons 0 (Pi.single j 1))
    have xh := (cut x).mpr (by simp [hx])
    have zero : x ⬝ᵥ T*ᵥy=0 := kill x xh
    rw [pair _ xh _ yh,nz,nz,hx] at zero
    change (A*ᵥFin.tail (L y).2) j=0
    simpa only [Fin.tail_cons,single_one_dotProduct] using (mul_eq_zero.mp zero).resolve_left (mul_ne_zero (by norm_num) bn)
  · rintro ⟨yh,zero⟩
    refine ⟨yh,fun x xh ↦ ?_⟩
    change x ⬝ᵥ T*ᵥy=0
    rw [pair _ xh _ yh,nz y,zero,dotProduct_zero,mul_zero]

private theorem conicPolar_radical_dimension {k : Type} [Field k] {n : ℕ}
    (A : Mat k 3) (L : Vec k n →ₗ[k] Vec k 5 × Vec k 4) (sur : Function.Surjective L)
    (H W : Submodule k (Vec k n)) (dim : finrank k H+1=n) (cut : ∀ x,x∈H ↔ (L x).2 0=0)
    (member : ∀ y,y∈W ↔ y∈H ∧ A*ᵥFin.tail (L y).2=0) : finrank k W+A.rank+1=n := by
  let N := (LinearMap.funLeft k k (@Fin.succ 3)).comp (((LinearMap.snd k _ _).comp L).comp H.subtype)
  have onto : Function.Surjective N := by
    intro z
    obtain ⟨x,hx⟩ := sur (0,Fin.cons 0 z)
    exact ⟨⟨x,(cut _).mpr (by rw [hx];rfl)⟩,by change Fin.tail (L x).2=z;rw [hx];rfl⟩
  let D := A.mulVecLin.comp N
  have img : D.range=A.mulVecLin.range := LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr onto)
  have ker : D.ker.map H.subtype=W := by
    ext x
    rw [member]
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.property,hz⟩
    · rintro ⟨xh,hx⟩
      exact ⟨⟨x,xh⟩,hx,rfl⟩
  have d := D.finrank_range_add_finrank_ker
  rw [img,finrank_range_mulVecLin,←Submodule.finrank_map_subtype_eq,ker] at d
  omega

private theorem cubicOnRelativeLine {K : Type} [Field K] {n : ℕ} (F : Poly K n) (hom : F.IsHomogeneous 3)
    (U W : Submodule K (Vec K n)) (inc : U≤W) (dim : finrank K U+1=finrank K W)
    (shift : ∀ x∈W,∀ u∈U,eval (x+u) F=eval x F) (active : ∃ x∈W,eval x F≠0) :
    ∃ (κ : K) (χ : Vec K n →ₗ[K] K),κ≠0 ∧ (∃ x∈W,χ x≠0) ∧ W⊓χ.ker=U ∧ ∀ x∈W,eval x F=κ*(χ x)^3 := by
  obtain ⟨p,χ,pw,one,ker⟩ := relativeHyperplane_equation inc dim
  have formula (x) (hx : x∈W) : eval x F=eval p F*(χ x)^3 := by
    let y := χ x • p
    have yw : y∈W := W.smul_mem _ pw
    have u : x-y∈U := ker ▸ ⟨W.sub_mem hx yw,by change χ (x-χ x • p)=0;rw [map_sub,map_smul,one,smul_eq_mul,mul_one,sub_self]⟩
    have eq := shift y yw (x-y) u
    rw [add_sub_cancel] at eq
    exact eq.trans ((hom.eval_smul (χ x) p).trans (mul_comm ..))
  obtain ⟨x,hx,live⟩ := active
  exact ⟨eval p F,χ,fun zero ↦ live (by rw [formula x hx,zero,zero_mul]),⟨p,pw,one ▸ one_ne_zero⟩,ker,formula⟩

/-- The ground radical common to all nonvertex polar directions of the
four-normal kernel, together with the cubic on its relative line. -/
structure PlaneConicRankTwoRadicalFlag {K : Type} [Field K] {n : ℕ} (F : Poly K n) (W : Submodule K (Vec K n)) : Prop where
  kernel_le : planeConicNormalKernel F≤W
  le_hyperplane : W≤planeConicHessianHyperplane F
  codimension : finrank K W+3=n
  relativeDimension : finrank K (planeConicNormalKernel F)+1=finrank K W
  radical : ∀ v∈planeConicNormalKernel F,v∉sectionVertexSpace F (planeConicHessianHyperplane F) →
    restrictedMatrixRadical (hessian F v) (planeConicHessianHyperplane F)=W
  cube : (∃ x∈W,eval x F≠0) → ∃ (κ : K) (χ : Vec K n →ₗ[K] K),κ≠0 ∧ (∃ x∈W,χ x≠0) ∧
    W⊓χ.ker=planeConicNormalKernel F ∧ ∀ x∈W,eval x F=κ*(χ x)^3

/-- The common original polar radical and its binary or ternary-quotient
geometry, retaining the actual rank of the marked conic. -/
structure PlaneConicPolarRadicalFlag {K : Type} [Field K] {n : ℕ}
    (F : Poly K n) (W : Submodule K (Vec K n)) (r : ℕ) : Prop where
  kernel_le : planeConicNormalKernel F≤W
  le_hyperplane : W≤planeConicHessianHyperplane F
  codimension : finrank K W+r+1=n
  radical : ∀ v∈planeConicNormalKernel F,v∉sectionVertexSpace F (planeConicHessianHyperplane F) →
    restrictedMatrixRadical (hessian F v) (planeConicHessianHyperplane F)=W
  translation : ∀ x∈W,∀ u∈planeConicNormalKernel F,eval (x+u) F=eval x F

theorem planeConicFive_polarRadicalFrame {K : Type} [Field K] [CharZero K] {n : ℕ}
    (F : Poly K n) (hom : F.IsHomogeneous 3) (A : Mat (Alg K) 3) (sym : A.IsSymm)
    (G : Poly (Alg K) 4) (cubic : G.IsHomogeneous 3)
    (L : Vec (Alg K) n →ₗ[Alg K] Vec (Alg K) 5 × Vec (Alg K) 4) (sur : Function.Surjective L)
    (form : ∀ x,eval x (geometric F)=dot (L x).1 (planeConicFiveValues A (L x).2)+eval (L x).2 G)
    (minimal : finrank K (sectionVertexSpace F (planeConicHessianHyperplane F))+5=n)
    (du : finrank K (planeConicNormalKernel F)+4=n) (dh : finrank K (planeConicHessianHyperplane F)+1=n)
    (free : ∀ x,x∈baseSpace (sectionVertexSpace F (planeConicHessianHyperplane F)) ↔ (L x).1 0=0 ∧ (L x).2=0)
    (normal : ∀ x,x∈baseSpace (planeConicNormalKernel F) ↔ (L x).2=0)
    (cut : ∀ x,x∈baseSpace (planeConicHessianHyperplane F) ↔ (L x).2 0=0) :
    ∃ W, PlaneConicPolarRadicalFlag F W A.rank ∧
      ∀ y,y∈baseSpace W ↔ (L y).2 0=0 ∧ A*ᵥFin.tail (L y).2=0 := by
  let H := planeConicHessianHyperplane F
  let E := sectionVertexSpace F H
  let U := planeConicNormalKernel F
  let k := Alg K
  let φ := algebraMap K k
  let e := extendVec (n:=n) φ
  have ground (D : Submodule K (Vec K n)) (y) : e y∈baseSpace D ↔ y∈D := by
    change y∈planeFieldPoints K (baseSpace D) ↔ _
    rw [show planeFieldPoints K (baseSpace D)=D from planeFieldPoints_extension D]
  change finrank K U+4=n at du
  change finrank K E+5=n at minimal
  obtain ⟨v,vu,ve⟩ := Set.not_subset.mp (show ¬(U : Set (Vec K n))⊆E from
    fun incl ↦ by have := Submodule.finrank_mono (show U≤E from incl);omega)
  let W := restrictedMatrixRadical (hessian F v) H
  have geom (u) (hu : u∈U) (out : u∉E) (y : Vec k n) :
      y∈baseSpace (restrictedMatrixRadical (hessian F u) H) ↔ y∈baseSpace H ∧ A*ᵥFin.tail (L y).2=0 := by
    have nn := (normal _).mp ((ground U u).mpr hu)
    have bn : (L (e u)).1 0≠0 := fun zero ↦ out ((ground E u).mp ((free _).mpr ⟨zero,nn⟩))
    rw [restrictedMatrixRadical_baseSpace,←show hessian (geometric F) (e u)=(hessian F u).map φ from Matrix.ext (hessianSamples_map φ F u)]
    exact conicPolar_radical_iff _ (hom.map _) A sym G cubic L sur form (baseSpace H) cut (e u) nn bn y
  have member := geom v vu ve
  have size := conicPolar_radical_dimension A L sur (baseSpace H) (baseSpace W) (by rwa [baseSpace_finrank]) cut member
  rw [baseSpace_finrank] at size
  have uw : U≤W := by
    intro u hu
    have zero := (normal _).mp ((ground U u).mpr hu)
    apply (ground W u).mp ((member _).mpr ⟨(cut _).mpr (congrFun zero 0),?_⟩)
    rw [zero,show Fin.tail (0 : Vec k 4)=0 from rfl,mulVec_zero]
  have identify (u) (hu : u∈U) (out : u∉E) : restrictedMatrixRadical (hessian F u) H=W :=
    Submodule.ext fun x ↦ (ground _ x).symm.trans (((geom u hu out _).trans (member _).symm).trans (ground W x))
  have val (x : Vec K n) (hx : x∈W) : φ (eval x F)=eval (L (e x)).2 G := by
    obtain ⟨xh,zero⟩ := (member _).mp ((ground W x).mpr hx)
    have all : planeConicFiveValues A (L (e x)).2=0 := by
      change Fin.cons (α:=fun _ : Fin 5 ↦ k) (Fin.tail (L (e x)).2 ⬝ᵥ (A*ᵥFin.tail (L (e x)).2)) ((L (e x)).2 0 • (L (e x)).2)=0
      rw [zero,dotProduct_zero,(cut _).mp xh,zero_smul]
      exact funext (Fin.cases rfl fun _ ↦ rfl)
    rw [MvPolynomial.map_eval,show eval (φ ∘ x) (map φ F)=eval (e x) (geometric F) from rfl,form,all]
    change _ ⬝ᵥ 0+_= _
    rw [dotProduct_zero,zero_add]
  refine ⟨W,⟨uw,inf_le_left,size,identify,?_⟩,fun y ↦ (member y).trans (and_congr_left' (cut y))⟩
  intro x xw u uu
  apply φ.injective
  rw [val _ (W.add_mem xw (uw uu)),val _ xw,show e (x+u)=e x+e u from funext fun i ↦ φ.map_add (x i) (u i),
    map_add,Prod.snd_add,(normal _).mp ((ground U u).mpr uu),add_zero]

theorem planeConicFive_rankTwo_radicalFrame {K : Type} [Field K] [CharZero K] {n : ℕ}
    (F : Poly K n) (hom : F.IsHomogeneous 3) (A : Mat (Alg K) 3) (sym : A.IsSymm) (rank : A.rank=2)
    (G : Poly (Alg K) 4) (cubic : G.IsHomogeneous 3)
    (L : Vec (Alg K) n →ₗ[Alg K] Vec (Alg K) 5 × Vec (Alg K) 4) (sur : Function.Surjective L)
    (form : ∀ x,eval x (geometric F)=dot (L x).1 (planeConicFiveValues A (L x).2)+eval (L x).2 G)
    (minimal : finrank K (sectionVertexSpace F (planeConicHessianHyperplane F))+5=n)
    (du : finrank K (planeConicNormalKernel F)+4=n) (dh : finrank K (planeConicHessianHyperplane F)+1=n)
    (free : ∀ x,x∈baseSpace (sectionVertexSpace F (planeConicHessianHyperplane F)) ↔ (L x).1 0=0 ∧ (L x).2=0)
    (normal : ∀ x,x∈baseSpace (planeConicNormalKernel F) ↔ (L x).2=0)
    (cut : ∀ x,x∈baseSpace (planeConicHessianHyperplane F) ↔ (L x).2 0=0) :
    ∃ W, PlaneConicRankTwoRadicalFlag F W ∧
      ∀ y,y∈baseSpace W ↔ (L y).2 0=0 ∧ A*ᵥFin.tail (L y).2=0 := by
  obtain ⟨W,flag,member⟩ := planeConicFive_polarRadicalFrame F hom A sym G cubic L sur form minimal du dh free normal cut
  have dim := flag.codimension
  rw [rank] at dim
  have rel : finrank K (planeConicNormalKernel F)+1=finrank K W := by omega
  exact ⟨W,⟨flag.kernel_le,flag.le_hyperplane,by omega,rel,flag.radical,
    cubicOnRelativeLine F hom _ W flag.kernel_le rel flag.translation⟩,member⟩

/-- Nonvanishing of the residual cubic on the geometric conic radical
produces a nonzero value on the actual ground-field space. -/
theorem planeConicFive_radical_active {K : Type} [Field K] [Infinite K] {n : ℕ}
    (F : Poly K n) (A : Mat (Alg K) 3) (G : Poly (Alg K) 4)
    (L : Vec (Alg K) n →ₗ[Alg K] Vec (Alg K) 5 × Vec (Alg K) 4) (sur : Function.Surjective L)
    (form : ∀ x,eval x (geometric F)=dot (L x).1 (planeConicFiveValues A (L x).2)+eval (L x).2 G)
    (W : Submodule K (Vec K n)) (member : ∀ y,y∈baseSpace W ↔ (L y).2 0=0 ∧ A*ᵥFin.tail (L y).2=0)
    (active : ∃ z : Vec (Alg K) 3,A*ᵥz=0 ∧ eval (Fin.cons 0 z) G≠0) : ∃ p∈W,eval p F≠0 := by
  by_contra! dead
  obtain ⟨z,rad,live⟩ := active
  obtain ⟨x,hx⟩ := sur (0,Fin.cons 0 z)
  have mem : x∈baseSpace W := (member x).mpr (by simpa only [hx,Fin.cons_zero,Fin.tail_cons,true_and] using rad)
  have van := baseSpace_vanishesOn W F dead x mem
  rw [form,hx] at van
  exact live (by simpa [dot] using van)

/-- Any prescribed marked frame in the minimal case cuts out the same
three rational spaces, including when the marked conic is a double line. -/
theorem planeConicFive_minimal_markedFrame {K : Type} [Field K] [CharZero K] {n r : ℕ}
    (F : Poly K n) (hom : F.IsHomogeneous 3) (shape : geomNormal F 4 5 fun M ↦ M.vanishesOnPlaneConic r)
    (A : Mat (Alg K) 3) (sym : A.IsSymm) (G : Poly (Alg K) 4) (cubic : G.IsHomogeneous 3)
    (L : Vec (Alg K) n →ₗ[Alg K] Vec (Alg K) 5 × Vec (Alg K) 4) (sur : Function.Surjective L)
    (form : ∀ x,eval x (geometric F)=dot (L x).1 (planeConicFiveValues A (L x).2)+eval (L x).2 G)
    (minimal : finrank K (sectionVertexSpace F (planeConicHessianHyperplane F))+5=n) :
    let H := planeConicHessianHyperplane F
    let E := sectionVertexSpace F H
    let U := planeConicNormalKernel F
    finrank K U+4=n ∧ finrank K H+1=n ∧
      (∀ v,v∈baseSpace E ↔ (L v).1 0=0 ∧ (L v).2=0) ∧
      (∀ v,v∈baseSpace U ↔ (L v).2=0) ∧ ∀ x,x∈baseSpace H ↔ (L x).2 0=0 := by
  let k := Alg K
  let H := planeConicHessianHyperplane F
  let E := sectionVertexSpace F H
  obtain ⟨V,dV,cutV,low,high⟩ := planeConicFive_groundHyperplane F hom shape A G L sur form
  have eqH : H=V := planeConicHessianHyperplane_eq low high
  have dim : finrank K H+1=n := eqH ▸ dV
  have cut (x : Vec k n) : x∈baseSpace H ↔ (L x).2 0=0 := eqH ▸ cutV x
  let N := (LinearMap.snd k (Vec k 5) (Vec k 4)).comp L
  let a := (LinearMap.proj 0 : Vec k 5 →ₗ[k] k).comp ((LinearMap.fst k _ _).comp L)
  let I := (a.vecCons N).ker
  have member (x) : x∈I ↔ (L x).1 0=0 ∧ (L x).2=0 := by
    refine ⟨fun hx ↦ ⟨congrFun (show a.vecCons N x=0 from hx) 0,funext fun j ↦ congrFun (show a.vecCons N x=0 from hx) j.succ⟩,?_⟩
    rintro ⟨h,z⟩
    exact funext (Fin.cases h fun j ↦ congrFun z j)
  have sub : I≤baseSpace E := by
    intro x hx
    obtain ⟨co,z⟩ := (member x).mp hx
    change x∈baseSpace (sectionVertexSpace F H)
    rw [sectionVertex_baseChange F hom,planeConicFive_sectionVertex_iff _ A sym G L sur form _ (by rwa [baseSpace_finrank]) cut]
    refine ⟨(cut x).mpr (congrFun z 0),?_,?_⟩
    · rw [z,show Fin.tail (0 : Vec k 4)=0 from rfl,mulVec_zero]
    · simp [co,z,show Fin.tail (0 : Vec k 4)=0 from rfl]
  have eq : baseSpace E=I := by
    apply (Submodule.eq_of_le_of_finrank_le sub ?_).symm
    rw [baseSpace_finrank]
    have rankP := (a.vecCons N).finrank_range_add_finrank_ker
    rw [finrank_fin_fun] at rankP
    have cap : finrank k (a.vecCons N).range≤5 := (a.vecCons N).range.finrank_le.trans_eq (finrank_fin_fun k)
    change finrank k (a.vecCons N).range + finrank k I=n at rankP
    change finrank K E+5=n at minimal
    change finrank K E≤finrank k I
    omega
  have free (x) : x∈baseSpace E ↔ (L x).1 0=0 ∧ (L x).2=0 := eq ▸ member x
  obtain ⟨U,_,du,normal⟩ := planeConicFive_kernelDescends F A G L sur form E free
  have eu := planeConicNormalKernel_eq F hom A G cubic L sur form U free normal
  exact ⟨eu ▸ du,dim,free,eu ▸ normal,cut⟩

/-- The marked rank-two radical remains the same for every prescribed
standard presentation as soon as the intrinsic vertex has minimal dimension. -/
theorem planeConicFive_minimal_markedRadical {K : Type} [Field K] [CharZero K] {n r : ℕ}
    (F : Poly K n) (hom : F.IsHomogeneous 3) (shape : geomNormal F 4 5 fun M ↦ M.vanishesOnPlaneConic r)
    (A : Mat (Alg K) 3) (sym : A.IsSymm) (rank : A.rank=2) (G : Poly (Alg K) 4) (cubic : G.IsHomogeneous 3)
    (L : Vec (Alg K) n →ₗ[Alg K] Vec (Alg K) 5 × Vec (Alg K) 4) (sur : Function.Surjective L)
    (form : ∀ x,eval x (geometric F)=dot (L x).1 (planeConicFiveValues A (L x).2)+eval (L x).2 G)
    (minimal : finrank K (sectionVertexSpace F (planeConicHessianHyperplane F))+5=n) :
    ∃ W,PlaneConicRankTwoRadicalFlag F W ∧ ∀ y,y∈baseSpace W ↔ (L y).2 0=0 ∧ A*ᵥFin.tail (L y).2=0 := by
  obtain ⟨du,dh,free,normal,cut⟩ := planeConicFive_minimal_markedFrame F hom shape A sym G cubic L sur form minimal
  exact planeConicFive_rankTwo_radicalFrame F hom A sym rank G cubic L sur form minimal du dh free normal cut

/-- If the original cubic has a rank-at-least-two marked conic and no
smooth conic presentation, its minimal section vertex determines a
codimension-three rational radical, including when the residual vanishes there. -/
theorem planeConicFive_nonsmooth_minimalRadical {K : Type} [Field K] [CharZero K] {n : ℕ}
    (F : Poly K n) (hom : F.IsHomogeneous 3) (shape : geomNormal F 4 5 fun M ↦ M.vanishesOnPlaneConic 2)
    (nonsmooth : ¬geomNormal F 4 5 fun M ↦ M.vanishesOnPlaneConic 3)
    (minimal : finrank K (sectionVertexSpace F (planeConicHessianHyperplane F))+5=n) :
    ∃ W,PlaneConicRankTwoRadicalFlag F W := by
  obtain ⟨M,model,J,A,inj,sym,lb,plane⟩ := shape
  have rank : A.rank=2 := by
    by_contra ne
    exact nonsmooth ⟨M,model,J,A,inj,sym,by omega,plane⟩
  obtain ⟨e,T,_,change⟩ := planeConicFive_markedCoordinates M J A inj plane
  obtain ⟨L,sur,form⟩ := planeConicFive_framePresentation _ M model A e T change
  obtain ⟨W,flag,_⟩ := planeConicFive_minimal_markedRadical F hom
    (r:=2) ⟨M,model,J,A,inj,sym,lb,plane⟩ A sym rank _ (homogeneous_linearPullback _ M.cubic) L sur form minimal
  exact ⟨W,flag⟩

end DimensionGrowth
