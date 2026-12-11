/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveSectionCount
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Frobenius.InvariantTraceResidual
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputFlagDescent
import Mathlib.Algebra.MvPolynomial.Funext

/-! The full four-normal kernel is the common radical of the polars
of the free directions. This characterization descends over the ground
field whenever the free directions do, including every smooth conic. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

/-- The ground-field points annihilated by every Hessian indexed by the
geometric vertex of the distinguished original hyperplane section. -/
@[expose] def planeConicNormalKernel {K : Type} [Field K] {n : ℕ} (F : Poly K n) : Submodule K (Vec K n) :=
  let E := baseSpace (sectionVertexSpace F (planeConicHessianHyperplane F))
  planeFieldPoints K (⨅ v : E,(hessian (geometric F) v.val).mulVecLin.ker)

/-- Each zero-normal direction is singular. Its polar is exactly the
combination of the five normal quadrics supplied by its free coefficients. -/
theorem planeConicFive_kernelPolar [CharZero k] (F : Poly k n) (hom : F.IsHomogeneous 3)
    (A : Mat k 3) (G : Poly k 4) (cubic : G.IsHomogeneous 3)
    (L : Vec k n →ₗ[k] Vec k 5 × Vec k 4)
    (form : ∀ x,eval x F=dot (L x).1 (planeConicFiveValues A (L x).2)+eval (L x).2 G)
    (v : Vec k n) (free : (L v).2=0) : v∈singularCone F ∧
      ∀ y,eval y (polar F v)=dot (L v).1 (planeConicFiveValues A (L y).2) := by
  have value (y : Vec k n) (t : k) : eval (y+t • v) F=eval y F+t*dot (L v).1 (planeConicFiveValues A (L y).2) := by
    rw [form,form,map_add,map_smul,Prod.snd_add,Prod.fst_add,show (t • L v).2=t • (L v).2 from rfl,show (t • L v).1=t • (L v).1 from rfl,free,smul_zero,add_zero]
    change ((L y).1+t • (L v).1) ⬝ᵥ _+_= (L y).1 ⬝ᵥ _+_+t*((L v).1 ⬝ᵥ _)
    rw [add_dotProduct,smul_dotProduct,smul_eq_mul]
    ring
  have polarValue (y) : eval y (polar F v)=dot (L v).1 (planeConicFiveValues A (L y).2) := by
    obtain ⟨f,vals,der⟩ := affineLine_polar_evaluation F y v
    let c := dot (L v).1 (planeConicFiveValues A (L y).2)
    have eq : f=Polynomial.C (eval y F)+Polynomial.X*Polynomial.C c := by
      apply Polynomial.funext
      intro t
      simp only [Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X]
      exact (vals t).trans (value y t)
    simpa [eq] using (der 0).symm
  have zero : eval (0 : Vec k 4) G=0 := by simpa using cubic.eval_smul (0:k) (0 : Vec k 4)
  have origin : eval v F=0 := by rw [form,free,zero];simp [planeConicFiveValues,quad,dot,Fin.tail,Fin.sum_univ_succ]
  refine ⟨⟨origin,fun i ↦ ?_⟩,polarValue⟩
  let y : Vec k n := Pi.single i 1
  have eq := cubic_add_polars hom y v
  have val := value y 1
  rw [one_smul,one_mul] at val
  rw [val,origin,polarValue] at eq
  have dz : eval v (polar F y)=0 := by linear_combination -eq
  simpa [polar,y,Pi.single_apply,ite_smul] using dz

private theorem kernel_mixedDifferences (F : Poly k n) (A : Mat k 3) (G : Poly k 4)
    (L : Vec k n →ₗ[k] Vec k 5 × Vec k 4) (sur : Function.Surjective L)
    (form : ∀ x,eval x F=dot (L x).1 (planeConicFiveValues A (L x).2)+eval (L x).2 G)
    (E : Submodule k (Vec k n)) (eFree : ∀ v,v∈E ↔ (L v).1 0=0 ∧ (L v).2=0) (h : Vec k n) :
    (L h).2=0 ↔ ∀ y v,v∈E → eval ((y+h)+v) F-eval (y+h) F=eval (y+v) F-eval y F := by
  have diff (y v : Vec k n) (hv : v∈E) : eval (y+v) F-eval y F=(L y).2 0*(Fin.tail (L v).1 ⬝ᵥ (L y).2) := by
    obtain ⟨c,z⟩ := (eFree v).mp hv
    rw [form,form,map_add,Prod.snd_add,z,add_zero,Prod.fst_add]
    change (((L y).1+(L v).1) ⬝ᵥ _+_)-((L y).1 ⬝ᵥ _+_)=_
    rw [add_dotProduct]
    have tail : (L v).1 ⬝ᵥ planeConicFiveValues A (L y).2=(L y).2 0*(Fin.tail (L v).1 ⬝ᵥ (L y).2) := by
      rw [dotProduct,Fin.sum_univ_succ]
      simp only [planeConicFiveValues,Fin.cons_zero,Fin.cons_succ,Pi.smul_apply,smul_eq_mul,c,zero_mul,zero_add]
      change (∑ j,(L v).1 j.succ*((L y).2 0*(L y).2 j))=_
      rw [dotProduct,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [Fin.tail];ring
    rw [tail]
    ring
  constructor
  · intro hn y v hv
    rw [diff _ _ hv,diff _ _ hv,map_add,Prod.snd_add,hn,add_zero]
  · intro fixed
    have test (y : Vec k n) (j : Fin 4) : ((L y).2 0+(L h).2 0)*((L y).2 j+(L h).2 j)=(L y).2 0*(L y).2 j := by
      obtain ⟨v,hv⟩ := sur (Fin.cons 0 (Pi.single j 1),0)
      have mem : v∈E := (eFree v).mpr (by rw [hv];exact ⟨rfl,rfl⟩)
      have eq := fixed y v mem
      rw [diff _ _ mem,diff _ _ mem,hv,map_add,Prod.snd_add] at eq
      simpa using eq
    have sq : (L h).2 0*(L h).2 0=0 := by simpa using test 0 0
    have z := (mul_eq_zero.mp sq).elim id id
    obtain ⟨y,hy⟩ := sur (0,Pi.single 0 1)
    funext j
    simpa [hy,z] using test y j

/-- If the free space is rational, all four normal directions have a
common rational kernel. The same geometric frame witnesses both spaces. -/
theorem planeConicFive_kernelDescends {K : Type} [Field K] [CharZero K] (F : Poly K n)
    (A : Mat (Alg K) 3) (G : Poly (Alg K) 4) (L : Vec (Alg K) n →ₗ[Alg K] Vec (Alg K) 5 × Vec (Alg K) 4)
    (sur : Function.Surjective L) (form : ∀ x,eval x (geometric F)=dot (L x).1 (planeConicFiveValues A (L x).2)+eval (L x).2 G)
    (E : Submodule K (Vec K n)) (free : ∀ v,v∈baseSpace E ↔ (L v).1 0=0 ∧ (L v).2=0) :
    ∃ U : Submodule K (Vec K n),E≤U ∧ finrank K U+4=n ∧ ∀ h,h∈baseSpace U ↔ (L h).2=0 := by
  let k := Alg K
  let N := (LinearMap.snd k (Vec k 5) (Vec k 4)).comp L
  have onto : Function.Surjective N := fun y ↦ by obtain ⟨x,hx⟩ := sur (0,y);exact ⟨x,congrArg Prod.snd hx⟩
  have test := kernel_mixedDifferences (geometric F) A G L sur form (baseSpace E) free
  have fixed (σ : k ≃ₐ[K] k) : geometricPlaneAction n σ N.ker=N.ker := by
    let T := extendVec (n:=n) σ.toRingHom
    have add (a b) : T (a+b)=T a+T b := funext fun i ↦ σ.map_add (a i) (b i)
    have val (x : Vec k n) : eval (T x) (geometric F)=σ (eval x (geometric F)) := by
      have same : σ.toRingHom.comp (algebraMap K k)=algebraMap K k := RingHom.ext σ.commutes
      have eq := MvPolynomial.map_eval σ.toRingHom x (geometric F)
      rw [geometric,MvPolynomial.map_map,same] at eq
      exact eq.symm
    apply Submodule.eq_of_le_of_finrank_eq _ (geometricPlaneAction_finrank σ _)
    rintro _ ⟨h,hh,rfl⟩
    apply (test (T h)).mpr
    intro y v hv
    let x := extendVec σ.symm.toRingHom y
    have yx : T x=y := funext fun i ↦ σ.apply_symm_apply (y i)
    have mem : v∈geometricPlaneAction n σ (baseSpace E) := by rwa [geometricPlaneAction_baseSpace]
    obtain ⟨w,hw,rfl⟩ := mem
    change eval ((y+T h)+T w) (geometric F)-eval (y+T h) (geometric F)=eval (y+T w) (geometric F)-eval y (geometric F)
    rw [←yx,←add,←add,←add,val,val,val,val,←map_sub,←map_sub,(test h).mp hh x w hw]
  let U := planeFieldPoints K N.ker
  have desc : baseSpace U=N.ker := baseSpace_of_galoisStable N.ker (fun σ ↦ congrArg SetLike.coe (fixed σ))
  have dim := N.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun,←desc,baseSpace_finrank] at dim
  exact ⟨U,fun x hx ↦ ((free _).mp (Submodule.subset_span ⟨x,hx,rfl⟩)).2,by omega,fun x ↦ desc ▸ Iff.rfl⟩

private theorem quadric_translate_iff [CharZero k] (Q : Poly k n) (hom : Q.IsHomogeneous 2) (h : Vec k n) :
    (∀ y,eval (y+h) Q=eval y Q) ↔ quadricHessian k n Q*ᵥh=0 := by
  have origin : eval (0 : Vec k n) Q=0 := by simpa using hom.eval_smul (0:k) (0:Vec k n)
  constructor
  · intro shift
    have root : eval h Q=0 := by simpa only [zero_add,origin] using shift 0
    funext i
    have eq := shift (Pi.single i 1)
    rw [quadric_normalIncrement hom,root,add_zero] at eq
    simpa using eq
  · intro zero y
    have diag := (quadricHessian_spec hom).2.2 h
    change h ⬝ᵥ quadricHessian k n Q*ᵥh=2*eval h Q at diag
    rw [zero,dotProduct_zero] at diag
    have root := (mul_eq_zero.mp diag.symm).resolve_left (by norm_num)
    rw [quadric_normalIncrement hom,zero,zero_dotProduct,root,add_zero,add_zero]

/-- Any normalized frame whose free space is the original section
vertex gives exactly the intrinsic normal kernel. -/
theorem planeConicNormalKernel_eq {K : Type} [Field K] [CharZero K] (F : Poly K n) (hom : F.IsHomogeneous 3)
    (A : Mat (Alg K) 3) (G : Poly (Alg K) 4) (cubic : G.IsHomogeneous 3)
    (L : Vec (Alg K) n →ₗ[Alg K] Vec (Alg K) 5 × Vec (Alg K) 4) (sur : Function.Surjective L)
    (form : ∀ x,eval x (geometric F)=dot (L x).1 (planeConicFiveValues A (L x).2)+eval (L x).2 G)
    (U : Submodule K (Vec K n))
    (free : ∀ v,v∈baseSpace (sectionVertexSpace F (planeConicHessianHyperplane F)) ↔ (L v).1 0=0 ∧ (L v).2=0)
    (normal : ∀ h,h∈baseSpace U ↔ (L h).2=0) : planeConicNormalKernel F=U := by
  let E := baseSpace (sectionVertexSpace F (planeConicHessianHyperplane F))
  let P := geometric F
  have g : P.IsHomogeneous 3 := hom.map _
  have diff (y v) (hv : v∈E) : eval (y+v) P-eval y P=eval y (polar P v) := by
    have sg := (planeConicFive_kernelPolar P g A G cubic L form v ((free v).mp hv).2).1
    have killed : eval v (polar P y)=0 := by simp [polar,smul_eq_C_mul,sg.2]
    rw [cubic_add_polars g,sg.1,killed,add_zero,add_zero]
    ring
  have eq : (⨅ v : E,(hessian P v.val).mulVecLin.ker)=baseSpace U := by
    ext h
    rw [Submodule.mem_iInf,normal,kernel_mixedDifferences P A G L sur form E free]
    constructor
    · intro ker y v hv
      rw [diff _ _ hv,diff _ _ hv]
      apply (quadric_translate_iff _ (cubicPolar_homogeneous g v) h).mpr _ y
      change (cubicHessianMap P v)*ᵥh=0
      rw [cubicHessianMap_apply g]
      exact ker ⟨v,hv⟩
    · intro trans v
      change (hessian P v.val)*ᵥh=0
      rw [←cubicHessianMap_apply g]
      apply (quadric_translate_iff _ (cubicPolar_homogeneous g v.val) h).mp
      intro y
      simpa only [diff _ _ v.property] using trans y v.val v.property
  change planeFieldPoints K (⨅ v : E,(hessian P v.val).mulVecLin.ker)=U
  rw [eq]
  exact planeFieldPoints_extension U

/-- On a smooth plane conic a single normalized frame displays the
original rational flag E ≤ U ≤ H, including all original vertex variables.
The codimensions are five, four and one respectively. -/
theorem planeConicFive_rankThree_kernelFrame {K : Type} [Field K] [CharZero K]
    (F : Poly K n) (hom : F.IsHomogeneous 3) (shape : geomNormal F 4 5 fun M ↦ M.vanishesOnPlaneConic 3) :
    let H := planeConicHessianHyperplane F
    let E := sectionVertexSpace F H
    ∃ (U : Submodule K (Vec K n)) (A : Mat (Alg K) 3) (G : Poly (Alg K) 4)
      (L : Vec (Alg K) n →ₗ[Alg K] Vec (Alg K) 5 × Vec (Alg K) 4),A.IsSymm ∧ 3≤A.rank ∧ G.IsHomogeneous 3 ∧
      Function.Surjective L ∧ (∀ x,eval x (geometric F)=dot (L x).1 (planeConicFiveValues A (L x).2)+eval (L x).2 G) ∧
      E≤U ∧ U≤H ∧ finrank K E+5=n ∧ finrank K U+4=n ∧ finrank K H+1=n ∧ (U : Set _)⊆singularCone F ∧
      (∀ x,x∈baseSpace E ↔ (L x).1 0=0 ∧ (L x).2=0) ∧ (∀ x,x∈baseSpace U ↔ (L x).2=0) ∧
      ∀ x,x∈baseSpace H ↔ (L x).2 0=0 := by
  obtain ⟨M,model,conic⟩ := shape
  obtain ⟨A,G,sym,full,cubic,L,sur,form⟩ := planeConicFive_presentation _ M model conic
  obtain ⟨V,dim,cut,low,high⟩ := planeConicFive_groundHyperplane F hom ⟨M,model,conic⟩ A G L sur form
  obtain ⟨H,_,cut',free⟩ := planeConicFive_freeDescent_of_noRadicalTranslation F hom ⟨M,model,conic⟩ A sym G L sur form
    (planeConicNoRadicalTranslation_of_rank A sym full G)
  have same : baseSpace H=baseSpace V := Submodule.ext fun x ↦ (cut' x).trans (cut x).symm
  have same' : H=V := by
    have eq := congrArg (planeFieldPoints K) same
    rwa [show planeFieldPoints K (baseSpace H)=H from planeFieldPoints_extension H,
      show planeFieldPoints K (baseSpace V)=V from planeFieldPoints_extension V] at eq
  subst V
  let E := sectionVertexSpace F H
  obtain ⟨U,sub,dimU,kernel⟩ := planeConicFive_kernelDescends F A G L sur form E free
  let ι := algebraMap K (Alg K)
  have normal {x : Vec K n} (hx : x∈U) : (L (extendVec ι x)).2=0 := (kernel _).mp (Submodule.subset_span ⟨x,hx,rfl⟩)
  have uh : U≤H := by
    intro x hx
    have lifted := (cut' _).mpr (congrFun (normal hx) 0)
    exact (show planeFieldPoints K (baseSpace H)=H from planeFieldPoints_extension H) ▸ lifted
  have singular : (U : Set _)⊆singularCone F := by
    intro x hx
    have sg := (planeConicFive_kernelPolar (geometric F) (hom.map _) A G cubic L form _ (normal hx)).1
    refine ⟨ι.injective ?_,fun i ↦ ι.injective ?_⟩
    · rw [map_zero,MvPolynomial.map_eval];exact sg.1
    · rw [map_zero,MvPolynomial.map_eval,←pderiv_map];exact sg.2 i
  have rational : rationalPlaneConicFiveFree F E := ⟨A,G,L,sur,form,free⟩
  dsimp only
  rw [planeConicHessianHyperplane_eq low high]
  exact ⟨U,A,G,L,sym,full,cubic,sur,form,sub,uh,(planeConicFive_freeInvariant F _ rational).1,dimU,dim,singular,free,kernel,cut'⟩

/-- The same normalized rank-three frame realizes the three intrinsic
original flag spaces and all their incidence and singularity properties. -/
theorem planeConicFive_rankThree_canonicalKernelFrame {K : Type} [Field K] [CharZero K]
    (F : Poly K n) (hom : F.IsHomogeneous 3) (shape : geomNormal F 4 5 fun M ↦ M.vanishesOnPlaneConic 3) :
    let H := planeConicHessianHyperplane F
    let E := sectionVertexSpace F H
    let U := planeConicNormalKernel F
    ∃ (A : Mat (Alg K) 3) (G : Poly (Alg K) 4)
      (L : Vec (Alg K) n →ₗ[Alg K] Vec (Alg K) 5 × Vec (Alg K) 4),A.IsSymm ∧ 3≤A.rank ∧ G.IsHomogeneous 3 ∧
      Function.Surjective L ∧ (∀ x,eval x (geometric F)=dot (L x).1 (planeConicFiveValues A (L x).2)+eval (L x).2 G) ∧
      E≤U ∧ U≤H ∧ finrank K E+5=n ∧ finrank K U+4=n ∧ finrank K H+1=n ∧ (U : Set _)⊆singularCone F ∧
      (∀ x,x∈baseSpace E ↔ (L x).1 0=0 ∧ (L x).2=0) ∧ (∀ x,x∈baseSpace U ↔ (L x).2=0) ∧
      ∀ x,x∈baseSpace H ↔ (L x).2 0=0 := by
  obtain ⟨U,A,G,L,sym,full,cubic,sur,form,sub,inside,dimE,dimU,dimH,singular,free,normal,cut⟩ :=
    planeConicFive_rankThree_kernelFrame F hom shape
  dsimp only
  rw [planeConicNormalKernel_eq F hom A G cubic L sur form U free normal]
  exact ⟨A,G,L,sym,full,cubic,sur,form,sub,inside,dimE,dimU,dimH,singular,free,normal,cut⟩

end DimensionGrowth
