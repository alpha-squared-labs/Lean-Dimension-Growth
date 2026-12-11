/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveKernelDescent
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveMinimalSection
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimensionTwoBinaryDeterminant
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreKernelProductHeight
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreKernelProductHeight
import Mathlib.LinearAlgebra.Matrix.Block

/-! The four free polars are the marked linear form times all four
normal forms. Their fourth determinant simultaneously retains the heights
of the hyperplane, the normal kernel and the vertex. -/
public noncomputable section
open Matrix Module MvPolynomial Height
namespace DimensionGrowth

private def conicChange {k : Type} [Field k] (t : Vec k 4) : Mat k 4 :=
  t 0 • (1 : Mat k 4) + Matrix.of fun i j ↦ if i=0 then t j else 0

private theorem conicChange_det {k : Type} [Field k] (t : Vec k 4) :
    (conicChange t).det=2*(t 0)^4 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [conicChange,Fin.prod_univ_succ]
    ring
  · intro i j lt
    change j < i at lt
    have ne : i≠0 := by intro eq;subst i;omega
    simp [conicChange,ne,lt.ne']

private theorem conicChange_apply {k : Type} [Field k] (t w : Vec k 4) :
    conicChange t *ᵥ w=t 0 • w+Pi.single 0 (t ⬝ᵥ w) := by
  rw [conicChange,add_mulVec,smul_mulVec,one_mulVec]
  congr 1
  ext i
  by_cases z : i=0
  · subst i;simp [Matrix.mulVec,dotProduct]
  · simp [Matrix.mulVec,dotProduct,z]

private theorem conicAxis_minor {k : Type} [Field k] [CharZero k] {n : ℕ}
    (F : Poly k n) (hom : F.IsHomogeneous 3) (W : Matrix (Fin 5) (Fin n) k)
    (N T : Matrix (Fin 4) (Fin n) k) (onto : Function.Surjective W.mulVec)
    (val : ∀ v,W *ᵥ v=0 → ∀ x y,x ⬝ᵥ hessian F v *ᵥ y=
      (N *ᵥ x) 0*((N *ᵥ y) ⬝ᵥ (T *ᵥ v))+(N *ᵥ y) 0*((N *ᵥ x) ⬝ᵥ (T *ᵥ v)))
    (p : Fin n) (b : Fin 4 → Fin n) (d : Fin 5 ⊕ Fin 4 → Fin n) :
    let D : Matrix (Fin 4) (Fin n) k := Matrix.of fun i ↦ hessian F (Pi.single p 1) *ᵥ Pi.single (b i) 1
    rowMinor (fromRows W D) d=2*(N 0 p)^4 * (rowMinor N b*rowMinor (fromRows W T) d) := by
  intro D
  let Z := (N.submatrix id b)ᵀ * conicChange (N.col p)
  have det : Z.det=rowMinor N b*(2*(N 0 p)^4) := by rw [Matrix.det_mul,Matrix.det_transpose,conicChange_det];rfl
  have eq := rowMinor_restrictedRows W onto D T Z (fun v hv ↦ by
    rw [show Z=_ from rfl,←mulVec_mulVec,conicChange_apply]
    ext i
    change (hessian F (Pi.single p 1) *ᵥ Pi.single (b i) 1) ⬝ᵥ v=_
    rw [dotProduct_comm,cubicHessian_triple_swap hom,val v hv,mulVec_single_one,mulVec_single_one]
    change _=N.col (b i) ⬝ᵥ ((N.col p) 0 • (T *ᵥ v)+Pi.single 0 (N.col p ⬝ᵥ (T *ᵥ v)))
    rw [dotProduct_add,dotProduct_smul,dotProduct_single,smul_eq_mul]) d
  rw [eq,det]
  ring

private theorem conicField_height (n : ℕ) : ∃ C≥(1:ℝ),∀ (k : Type) [Field k] [NumberField k]
    (F : Poly k n) (W : Matrix (Fin 5) (Fin n) k) (N T : Matrix (Fin 4) (Fin n) k),
    F.IsHomogeneous 3 → Function.Surjective W.mulVec → Function.Surjective N.mulVec →
    Function.Surjective (fromRows W T).mulVec →
    (∀ v,W *ᵥ v=0 → ∀ x y,x ⬝ᵥ hessian F v *ᵥ y=
      (N *ᵥ x) 0*((N *ᵥ y) ⬝ᵥ (T *ᵥ v))+(N *ᵥ y) 0*((N *ᵥ x) ⬝ᵥ (T *ᵥ v))) →
    mulHeight (N 0)^4*planeHeight N.mulVecLin.ker*planeHeight (fromRows W T).mulVecLin.ker ≤
      C^finrank ℚ k*coeffHeight F^4*planeHeight W.mulVecLin.ker := by
  classical
  let I := Fin n × Fin n × Fin n
  obtain ⟨h,hh,samples⟩ := rationalHessianSamples_height (fun t : I ↦ Pi.single t.1 (1:ℚ))
    (fun t ↦ t.2.1) (fun t ↦ t.2.2)
  let m := (Nat.factorial 9:ℝ)
  have hm : 1≤m := by norm_num [m,Nat.factorial]
  refine ⟨m*h^4,one_le_mul_of_one_le_of_one_le hm (one_le_pow₀ hh),?_⟩
  intro k _ _ F W N T hom onto surN surP val
  let P := fromRows W T
  have independent {α : Type} [Fintype α] (S : Matrix α (Fin n) k) (sur : Function.Surjective S.mulVec) :
      LinearIndependent k S.row := linearIndependent_iff_card_eq_finrank_span.mpr
    (by rw [Set.finrank,S.finrank_span_range_row,Matrix.mulVec_surjective_iff_rank_eq_card.mp sur])
  obtain ⟨b,nb⟩ := some_minor_ne_zero N (independent _ surN)
  obtain ⟨d,nd⟩ := some_minor_ne_zero P (independent _ surP)
  obtain ⟨w,nw⟩ := some_minor_ne_zero W (independent _ onto)
  have a : N 0≠0 := (independent _ surN).ne_zero 0
  obtain ⟨p,np⟩ := Function.ne_iff.mp a
  let S (t : I) := hessian F (Pi.single t.1 1) t.2.1 t.2.2
  let X (t : Fin n × (Fin 4 → Fin n) × (Fin 5 ⊕ Fin 4 → Fin n)) :=
    ((N 0)^4) t.1 * (rowMinor N t.2.1*rowMinor P t.2.2)
  let Z (t : (Fin 5 → Fin n) × I) := rowMinor W t.1*(S^4) t.2
  have nonW : rowMinor W≠0 := fun eq ↦ nw (congrFun eq w)
  have point (ν : AbsoluteValue k ℝ) {c : ℝ} (one : 1≤c) (cost : IsNonarchimedean ν ∨ m≤c) (t) :
      ν ((2:k)*X t)≤c*(⨆ i,ν (rowMinor W i))*(⨆ i,ν (S i))^4 := by
    let D : Matrix (Fin 4) (Fin n) k := Matrix.of fun i ↦ hessian F (Pi.single t.1 1) *ᵥ Pi.single (t.2.1 i) 1
    have bound (i j) : ν (D i j)≤⨆ q,ν (S q) := by
      change ν ((hessian F (Pi.single t.1 1) *ᵥ Pi.single (t.2.1 i) 1) j)≤_
      rw [mulVec_single_one]
      exact Finite.le_ciSup (fun q ↦ ν (S q)) (t.1,j,t.2.1 i)
    have id := conicAxis_minor F hom W N T onto val t.1 t.2.1 t.2.2
    change rowMinor (fromRows W D) _=_ at id
    rw [←show rowMinor (fromRows W D) t.2.2=2*X t from id.trans (by dsimp [X,P];ring)]
    exact binaryRows_localMinor ν one cost W D nonW bound _
  let _ : Nonempty (Fin n) := ⟨p⟩
  have nx : X (p,b,d)≠0 := mul_ne_zero (pow_ne_zero 4 np) (mul_ne_zero nb nd)
  have ns : S≠0 := by
    intro zero
    let ν := (Classical.arbitrary (NumberField.InfinitePlace k)).val
    have eq := point ν hm (Or.inr le_rfl) (p,b,d)
    simp only [zero,Pi.zero_apply,map_zero,ciSup_const,zero_pow (by decide : 4≠0),mul_zero] at eq
    exact (ν.pos (mul_ne_zero (by norm_num) nx)).not_ge eq
  obtain ⟨s,hs⟩ := Function.ne_iff.mp ns
  have nz : Z≠0 := fun eq ↦ mul_ne_zero nw (pow_ne_zero 4 hs) (congrFun eq (w,s))
  have loc (ν : AbsoluteValue k ℝ) {c : ℝ} (one : 1≤c) (cost : IsNonarchimedean ν ∨ m≤c) (t) :
      ν ((2:k)*X t)≤c*(⨆ j,ν (Z j)) := by
    obtain ⟨u,hu⟩ := exists_eq_ciSup_of_finite (f:=fun i ↦ ν (rowMinor W i))
    obtain ⟨v,hv⟩ := exists_eq_ciSup_of_finite (f:=fun i ↦ ν (S i))
    have raw := point ν one cost t
    rw [←hu,←hv,mul_assoc,show ν (rowMinor W u)*ν (S v)^4=ν (Z (u,v)) by simp [Z]] at raw
    exact raw.trans (mul_le_mul_of_nonneg_left (Finite.le_ciSup (fun j ↦ ν (Z j)) (u,v)) (zero_le_one.trans one))
  have glob := height_of_placeBounds (fun t ↦ (2:k)*X t) nz hm (fun ν t ↦ loc ν hm (Or.inr le_rfl) t)
    (fun ν v t ↦ by simpa only [one_mul] using loc ν le_rfl (Or.inl v) t)
  have nprod : (fun t : (Fin 4 → Fin n) × (Fin 5 ⊕ Fin 4 → Fin n) ↦ rowMinor N t.1*rowMinor P t.2)≠0 :=
    fun e ↦ mul_ne_zero nb nd (congrFun e (b,d))
  rw [show mulHeight (fun t ↦ (2:k)*X t)=mulHeight X from mulHeight_smul_eq_mulHeight X (by norm_num : (2:k)≠0),
    show X=_ from rfl,mulHeight_fun_mul_eq (show (N 0)^4≠0 from fun e ↦ pow_ne_zero 4 np (congrFun e p)) nprod,
    mulHeight_fun_mul_eq (fun e ↦ nb (congrFun e b)) (fun e ↦ nd (congrFun e d)),
    mulHeight_pow,show Z=_ from rfl,mulHeight_fun_mul_eq nonW (fun e ↦ pow_ne_zero 4 hs (congrFun e s)),
    mulHeight_pow,NumberField.totalWeight_eq_finrank] at glob
  have tensor : mulHeight S≤h^finrank ℚ k*coeffHeight F := by simpa only [S,map_coordinateAxis] using samples k F hom.totalDegree_le
  rw [commonKernel_planeHeight N (independent _ surN),sumRows_kernelHeight P surP,
    commonKernel_planeHeight W (independent _ onto),mul_assoc]
  refine glob.trans ?_
  calc
    _ ≤ m^finrank ℚ k*(mulHeight (rowMinor W)*(h^finrank ℚ k*coeffHeight F)^4) := by gcongr
    _ = _ := by rw [mul_pow,mul_pow,pow_right_comm h];ring

theorem planeConicFive_freeMixed {k : Type} [Field k] [CharZero k] {n : ℕ}
    (F : Poly k n) (hom : F.IsHomogeneous 3) (A : Mat k 3) (G : Poly k 4) (cubic : G.IsHomogeneous 3)
    (L : Vec k n →ₗ[k] Vec k 5 × Vec k 4)
    (form : ∀ x,eval x F=dot (L x).1 (planeConicFiveValues A (L x).2)+eval (L x).2 G)
    (v : Vec k n) (free : (L v).1 0=0) (zero : (L v).2=0) (x y : Vec k n) :
    x ⬝ᵥ hessian F v *ᵥ y=(L x).2 0*((L y).2 ⬝ᵥ Fin.tail (L v).1)+(L y).2 0*((L x).2 ⬝ᵥ Fin.tail (L v).1) := by
  have val (x : Vec k n) : eval x (polar F v)=(L x).2 0*((L x).2 ⬝ᵥ Fin.tail (L v).1) := by
    rw [(planeConicFive_kernelPolar F hom A G cubic L form v zero).2]
    change (∑ i,(L v).1 i*planeConicFiveValues A (L x).2 i)=_
    rw [Fin.sum_univ_succ]
    simp only [free,zero_mul,zero_add,planeConicFiveValues,Fin.cons_succ,Pi.smul_apply,smul_eq_mul,
      dotProduct,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [Fin.tail];ring
  have mixed := quadric_normalIncrement (cubicPolar_homogeneous hom v) x y
  rw [show quadricHessian k n (polar F v)=hessian F v from cubicHessianMap_apply hom v,dotProduct_comm _ x,val,val,val,map_add,Prod.snd_add,
    Pi.add_apply,add_dotProduct] at mixed
  linear_combination -mixed

/-- Over any fixed number field the product of the actual vertex height,
the fourth power of the marked hyperplane height and the normal-kernel height
is bounded by the fourth coefficient-height power times the free-space height. -/
theorem planeConicFive_minimalFreePolarHeight (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C≥(1:ℝ),∀ (F : Poly K n) (r : ℕ), F.IsHomogeneous 3 →
      (geomNormal F 4 5 fun Q ↦ Q.vanishesOnPlaneConic r) →
      finrank K (sectionVertexSpace F (planeConicHessianHyperplane F))+5=n →
      let H := planeConicHessianHyperplane F
      planeHeight (kernelSpace F)*planeHeight H^4*planeHeight (planeConicNormalKernel F) ≤
        C*coeffHeight F^4*planeHeight (sectionVertexSpace F H) := by
  classical
  obtain ⟨c,hc,price⟩ := conicField_height n
  refine ⟨c^finrank ℚ K,one_le_pow₀ hc,?_⟩
  intro F r hom shape minimal H
  let E := sectionVertexSpace F H
  let U := planeConicNormalKernel F
  let k := Alg K
  obtain ⟨A,G,L,_,_,cubic,sur,form,_,_,_,_,_,free,ker,cut⟩ :=
    planeConicFive_minimalKernelFrame F hom shape minimal
  let N := ((LinearMap.snd k _ _).comp L).toMatrix'
  let O := ((LinearMap.fst k _ _).comp L).toMatrix'
  let W := prependFlagRow (O 0) N
  let T := O.submatrix Fin.succ id
  let P := fromRows W T
  have norm (x) : N *ᵥ x=(L x).2 := LinearMap.toMatrix'_mulVec _ _
  have out (x) : O *ᵥ x=(L x).1 := LinearMap.toMatrix'_mulVec _ _
  have wv (x) : W *ᵥ x=Fin.cons ((L x).1 0) (L x).2 := by
    rw [show W=_ from rfl,prependFlagRow_mulVec,norm,show O 0 ⬝ᵥ x=(L x).1 0 from congrFun (out x) 0]
  have tv (x) : T *ᵥ x=Fin.tail (L x).1 := funext fun j ↦ congrFun (out x) j.succ
  have ck (x) : W *ᵥ x=0 ↔ (L x).1 0=0 ∧ (L x).2=0 := by
    rw [wv]
    exact ⟨fun eq ↦ ⟨congrFun eq 0,funext fun j ↦ congrFun eq j.succ⟩,fun ⟨f,g⟩ ↦ by rw [f,g];funext i;cases i using Fin.cases <;> rfl⟩
  have pk (x) : P *ᵥ x=0 ↔ L x=0 := by
    rw [show P=_ from rfl,fromRows_mulVec,wv,tv]
    constructor
    · intro eq
      apply Prod.ext
      · ext i
        cases i using Fin.cases with
        | zero => exact congrFun eq (.inl 0)
        | succ j => exact congrFun eq (.inr j)
      · exact funext fun i ↦ congrFun eq (.inl i.succ)
    · intro eq
      rw [eq]
      ext i
      rcases i with i|i
      · cases i using Fin.cases <;> rfl
      · rfl
  have wsur : Function.Surjective W.mulVec := fun z ↦ by
    obtain ⟨x,hx⟩ := sur (Fin.cons (z 0) 0,Fin.tail z)
    exact ⟨x,(wv x).trans (by rw [hx];exact Fin.cons_self_tail z)⟩
  have nsur : Function.Surjective N.mulVec := fun z ↦ by
    obtain ⟨x,hx⟩ := sur (0,z)
    exact ⟨x,(norm x).trans (congrArg Prod.snd hx)⟩
  have psur : Function.Surjective P.mulVec := fun z ↦ by
    obtain ⟨x,hx⟩ := sur (Fin.cons (z (.inl 0)) (z ∘ Sum.inr),fun j ↦ z (.inl j.succ))
    refine ⟨x,?_⟩
    rw [show P=_ from rfl,fromRows_mulVec,wv,tv,hx]
    funext i
    rcases i with i|i
    · cases i using Fin.cases <;> rfl
    · rfl
  have vertex : L.ker=baseSpace (kernelSpace F) := by
    rw [show baseSpace (kernelSpace F)=kernelSpace (geometric F) from scalarExtension_cubicKernel F]
    apply Submodule.eq_of_le_of_finrank_eq
    · intro v hv
      apply Submodule.subset_span
      change polar (geometric F) v=0
      apply MvPolynomial.funext
      intro y
      have v0 : L v=0 := hv
      rw [(planeConicFive_kernelPolar (geometric F) (hom.map _) A G cubic L form v (congrArg Prod.snd v0)).2,v0]
      simp [dot]
    · obtain ⟨sys,model,conic⟩ := shape
      have ef := (planeConicFive_effective_hessian (geometric F) (hom.map _) sys model conic).1
      have dim := (vertex_kernel_rank (geometric F)).2
      have kd : 9+finrank k (kernelSpace (geometric F))=n := by
        rw [←ef,kernelSpace,(vertex_kernel_rank _).1,Submodule.span_eq]
        exact dim
      have dl := L.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_prod,finrank_fin_fun,finrank_fin_fun,finrank_fin_fun] at dl
      exact Nat.add_left_cancel (dl.trans kd.symm)
  obtain ⟨D,finite,_,contains,_⟩ := commonField_geometricPlanes K (fun _ : Unit ↦ baseSpace E)
    (fun i : (Fin 5 ⊕ Fin 4) × Fin n ↦ P i.1 i.2)
  let _ : FiniteDimensional K D := finite
  let _ : NumberField D := NumberField.of_module_finite K D
  let φ := D.val.toRingHom
  let ex := extendVec (n:=n) φ
  let W' : Matrix (Fin 5) (Fin n) D := Matrix.of fun i j ↦ ⟨W i j,contains (.inl i,j)⟩
  let T' : Matrix (Fin 4) (Fin n) D := Matrix.of fun i j ↦ ⟨T i j,contains (.inr i,j)⟩
  let N' := W'.submatrix Fin.succ id
  let P' := fromRows W' T'
  have wm : W'.map φ=W := rfl
  have nm : N'.map φ=N := rfl
  have tm : T'.map φ=T := rfl
  have pm : P'.map φ=P := by ext i j;cases i <;> rfl
  have ontoW := descends_surjective (E:=k) W' (wm.symm ▸ wsur)
  have ontoN := descends_surjective (E:=k) N' (nm.symm ▸ nsur)
  have ontoP := descends_surjective (E:=k) P' (pm.symm ▸ psur)
  let f := map (algebraMap K D) F
  have fext : map φ f=geometric F := by
    rw [show f=_ from rfl,MvPolynomial.map_map]
    exact congrArg (fun h : K →+* k ↦ map h F) (RingHom.ext D.val.commutes)
  have mv {α : Type} (J : Matrix α (Fin n) D) (x : Vec D n) :
      φ ∘ (J *ᵥ x)=(J.map φ)*ᵥ ex x := funext (φ.map_mulVec J x)
  have zero {α : Type} : φ ∘ (0 : α → D)=0 := funext fun _ ↦ φ.map_zero
  have eqzero {α : Type} (z : α → D) : z=0 ↔ φ ∘ z=0 := ⟨fun e ↦ e ▸ zero,
    fun e ↦ funext fun i ↦ φ.injective ((congrFun e i).trans φ.map_zero.symm)⟩
  have mix (v) (hv : W' *ᵥ v=0) (x y) :
      x ⬝ᵥ hessian f v *ᵥ y=(N' *ᵥ x) 0*((N' *ᵥ y) ⬝ᵥ (T' *ᵥ v))+(N' *ᵥ y) 0*((N' *ᵥ x) ⬝ᵥ (T' *ᵥ v)) := by
    apply φ.injective
    have mat : (hessian f v).map φ=hessian (geometric F) (ex v) := by
      rw [←fext]
      exact Matrix.ext fun i j ↦ (hessianSamples_map φ f v i j).symm
    have h0 : W *ᵥ ex v=0 := (mv W' v).symm.trans ((eqzero _).mp hv)
    have a (x) : φ ((N' *ᵥ x) 0)=(L (ex x)).2 0 := congrFun ((mv N' x).trans (norm _)) 0
    rw [φ.map_dotProduct,mv,mat,map_add,map_mul,map_mul,φ.map_dotProduct,φ.map_dotProduct,
      mv,mv,mv,tm,nm,norm,norm,tv,a,a]
    exact planeConicFive_freeMixed _ (hom.map _) A G cubic L form _ ((ck _).mp h0).1 ((ck _).mp h0).2 _ _
  have descended (S : Submodule K (Vec K n)) :
      planeFieldPoints D (baseSpace S)=planeFieldExtension D S := by
    change planeFieldPoints D (planeFieldExtension (Alg K) S)=_
    rw [←planeFieldExtension_tower (L:=D),planeFieldPoints_extension]
  have kW : W'.mulVecLin.ker=planeFieldExtension D E := by
    rw [←descended];ext v
    change W' *ᵥ v=0 ↔ ex v∈baseSpace E
    rw [eqzero,mv,wm,ck,free]
  have kN : N'.mulVecLin.ker=planeFieldExtension D U := by
    rw [←descended];ext v
    change N' *ᵥ v=0 ↔ ex v∈baseSpace U
    rw [eqzero,mv,nm,norm,ker]
  have kP : P'.mulVecLin.ker=planeFieldExtension D (kernelSpace F) := by
    rw [←descended];ext v
    change P' *ᵥ v=0 ↔ ex v∈baseSpace (kernelSpace F)
    rw [eqzero,mv,pm,pk,←vertex]
    rfl
  have kH : (dotProductEquiv D _ (N' 0)).ker=planeFieldExtension D H := by
    rw [←descended];ext v
    change (N' *ᵥ v) 0=0 ↔ ex v∈baseSpace H
    rw [cut,←norm,←nm,←mv]
    exact ⟨fun z ↦ (congrArg φ z).trans φ.map_zero,fun z ↦ φ.injective (z.trans φ.map_zero.symm)⟩
  have na : N' 0≠0 := by
    obtain ⟨v,hv⟩ := ontoN (Pi.single 0 1)
    intro h
    have eq := congrFun hv 0
    change N' 0 ⬝ᵥ v=_ at eq
    simp [h] at eq
  have hh := hyperplane_height_le_givenNormal _ (N' 0) na kH
  have main := price D f W' N' T' (hom.map _) ontoW ontoN ontoP mix
  have ph (S : Submodule D (Vec D n)) : 0≤planeHeight S := (mulHeight_pos _).le
  have cap : planeHeight (planeFieldExtension D (kernelSpace F))*planeHeight (planeFieldExtension D H)^4*
      planeHeight (planeFieldExtension D U) ≤c^finrank ℚ D*coeffHeight f^4*planeHeight (planeFieldExtension D E) := by
    rw [←kN,←kP,←kW]
    calc
      _ ≤ planeHeight P'.mulVecLin.ker*mulHeight (N' 0)^4*planeHeight N'.mulVecLin.ker := by gcongr <;> apply ph
      _ = _ := by ring
      _ ≤ _ := main
  rw [planeHeight_fieldExtension,planeHeight_fieldExtension,planeHeight_fieldExtension,planeHeight_fieldExtension,
    show f=_ from rfl,coefficientHeight_extension,←finrank_mul_finrank ℚ K D,pow_mul] at cap
  have cp : 0≤c^finrank ℚ K := pow_nonneg (zero_le_one.trans hc) _
  change planeHeight (kernelSpace F)*planeHeight H^4*planeHeight U≤c^finrank ℚ K*coeffHeight F^4*planeHeight E
  have pos : 0≤c^finrank ℚ K*coeffHeight F^4*planeHeight E := mul_nonneg (mul_nonneg cp (by positivity)) (mulHeight_pos _).le
  apply le_of_pow_le_pow_left₀ (finrank_pos.ne' : finrank K D≠0) pos
  simpa only [mul_pow,pow_right_comm (planeHeight H) 4 (finrank K D),pow_right_comm (coeffHeight F) 4 (finrank K D)] using cap

/-- For a smooth conic the section vertex always has codimension five. -/
theorem planeConicFive_freePolarHeight (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C≥(1:ℝ),∀ (F : Poly K n), F.IsHomogeneous 3 →
      (geomNormal F 4 5 fun Q ↦ Q.vanishesOnPlaneConic 3) →
      let H := planeConicHessianHyperplane F
      planeHeight (kernelSpace F)*planeHeight H^4*planeHeight (planeConicNormalKernel F) ≤
        C*coeffHeight F^4*planeHeight (sectionVertexSpace F H) := by
  obtain ⟨C,one,price⟩ := planeConicFive_minimalFreePolarHeight K n
  exact ⟨C,one,fun F hom shape ↦ price F 3 hom shape (planeConicFive_rankThree_canonicalFree F hom shape).2⟩

end DimensionGrowth
