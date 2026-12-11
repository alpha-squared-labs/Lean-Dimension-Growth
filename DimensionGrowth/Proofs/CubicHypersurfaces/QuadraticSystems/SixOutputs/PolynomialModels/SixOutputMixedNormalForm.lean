/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.ConjugateModels.SixOutputGroundKernel
import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightRayFrame
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicMonomialWeights
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryRankTwoScalarSum

/-! Ground-field normal coordinates for the six quaternary quadrics whose
projection kernel is a pure mixed tensor. -/

@[expose] public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth.SixOutputMixedFrame
variable {k : Type} [Field k]

/-- The six quadratic products after aligning the two factors of the kernel. -/
def values (x : Vec k 4) : Vec k 6 :=
  ![x 0 ^ 2,x 0*x 1,x 1 ^ 2,x 0*x 3,x 1*x 2,x 1*x 3]

/-- The cubic monomials outside the degree-three part of the six-output ideal.
The second entry is the cube of the rank-one base direction. -/
def remainder (x : Vec k 4) : Vec k 5 :=
  ![x 0*x 2^2,x 2^3,x 2^2*x 3,x 2*x 3^2,x 3^3]

private def pairs : Vec (Fin 4 × Fin 4) 6 :=
  ![(0,0),(0,1),(1,1),(0,3),(1,2),(1,3)]

private def triples : Vec (Fin 4 × Fin 4 × Fin 4) 5 :=
  ![(0,2,2),(2,2,2),(2,2,3),(2,3,3),(3,3,3)]

private theorem cubic_cases : ∀ i j l : Fin 4,
    (∃ (h : Fin 4) (s : Fin 6), [i,j,l].Perm [h,(pairs s).1,(pairs s).2]) ∨
    ∃ s : Fin 5, [i,j,l].Perm [(triples s).1,(triples s).2.1,(triples s).2.2] := by
  decide

private def cubicSpace (k : Type) [Field k] : Submodule k (Vec k 4 → k) where
  carrier := {f | ∃ (J : Vec k 4 →ₗ[k] Vec k 6) (c : Vec k 5), ∀ x,
    f x = dot (J x) (values x) + dot c (remainder x)}
  zero_mem' := ⟨0,0,fun x ↦ by change 0 = 0 ⬝ᵥ _ + 0 ⬝ᵥ _; simp⟩
  add_mem' := by
    rintro f g ⟨J,a,h⟩ ⟨L,b,q⟩
    exact ⟨J+L,a+b,fun x ↦ by
      change f x + g x = (J x+L x) ⬝ᵥ _ + (a+b) ⬝ᵥ _
      rw [add_dotProduct,add_dotProduct,h,q]; unfold dot dotProduct; abel⟩
  smul_mem' := by
    rintro c f ⟨J,a,h⟩
    exact ⟨c • J,c • a,fun x ↦ by
      change c * f x = (c • J x) ⬝ᵥ _ + (c • a) ⬝ᵥ _
      rw [smul_dotProduct,smul_dotProduct,h,mul_add]; rfl⟩

private theorem triple_mem (i j l : Fin 4) :
    (fun x : Vec k 4 ↦ x i*x j*x l) ∈ cubicSpace k := by
  rcases cubic_cases i j l with ⟨h,s,perm⟩ | ⟨s,perm⟩
  · let J := (LinearMap.single k (fun _ : Fin 6 ↦ k) s).comp
      (LinearMap.proj h : Vec k 4 →ₗ[k] k)
    refine ⟨J,0,fun x ↦ ?_⟩
    change _ = Pi.single s (x h) ⬝ᵥ _ + 0 ⬝ᵥ _
    rw [single_dotProduct,zero_dotProduct,add_zero]
    have pair : values x s=x (pairs s).1*x (pairs s).2 := by
      fin_cases s <;> simp [values,pairs,pow_two]
    have hit := (perm.map x).prod_eq
    simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,← mul_assoc,pair] using hit
  · refine ⟨0,Pi.single s 1,fun x ↦ ?_⟩
    change _ = 0 ⬝ᵥ _ + Pi.single s 1 ⬝ᵥ _
    rw [zero_dotProduct,zero_add,single_dotProduct,one_mul]
    have term : remainder x s=x (triples s).1*x (triples s).2.1*x (triples s).2.2 := by
      fin_cases s <;> simp [remainder,triples,pow_succ,mul_assoc]
    have hit := (perm.map x).prod_eq
    simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,← mul_assoc,term] using hit

/-- Over every field, a linear shear in the six free coordinates removes
every cubic term except the five displayed residual monomials. -/
theorem cubicShear (G : Poly k 4) (hom : G.IsHomogeneous 3) :
    ∃ (J : Vec k 4 →ₗ[k] Vec k 6) (c : Vec k 5), ∀ x,
      eval x G = dot (J x) (values x) + dot c (remainder x) := by
  change (fun x ↦ eval x G) ∈ cubicSpace k
  have expand : (fun x ↦ eval x G) = ∑ d ∈ G.support, fun x ↦ eval x (monomial d (G.coeff d)) := by
    funext x
    simpa only [Finset.sum_apply,map_sum] using congrArg (eval x) G.as_sum
  rw [expand]
  apply Submodule.sum_mem
  intro d hd
  have deg : d.degree=3 := by rw [Finsupp.degree_eq_weight_one]; exact hom (mem_support_iff.mp hd)
  obtain ⟨i,j,l,eq⟩ := cubic_exponent_triple deg
  have term (x : Vec k 4) : eval x (monomial d (G.coeff d))=G.coeff d*(x i*x j*x l) := by
    have mono : monomial d (G.coeff d)=C (G.coeff d)*X i*X j*X l := by
      change _ = monomial 0 _ * monomial _ 1 * monomial _ 1 * monomial _ 1
      simp only [monomial_mul_monomial,zero_add,mul_one,←eq]
    rw [mono]; simp [mul_assoc]
  rw [show (fun x ↦ eval x (monomial d (G.coeff d)))=G.coeff d • (fun x : Vec k 4 ↦ x i*x j*x l) from
    funext term]
  exact (cubicSpace k).smul_mem (G.coeff d) (triple_mem i j l)

private theorem firstColumn (a : Vec k 2) (ha : a ≠ 0) :
    ∃ U : Vec k 2 ≃ₗ[k] Vec k 2, U ![1,0]=a := by
  let e : Vec k 2 := ![1,0]
  have ne : e ≠ 0 := fun zero ↦ one_ne_zero (congrFun zero 0)
  let E := LinearEquiv.toSpanNonzeroSingleton k _ e ne
  let A := LinearEquiv.toSpanNonzeroSingleton k _ a ha
  obtain ⟨U,h⟩ := Submodule.exists_linearEquiv_restrict_eq (E.symm.trans A)
  have h₁ : (A 1).val=U (E 1).val := by simpa only [LinearEquiv.trans_apply,E.symm_apply_apply] using h (E 1)
  exact ⟨U,by simpa [E,A,e] using h₁.symm⟩

private def square (u : Vec k 2) : Vec k 7 := ![u 0^2,u 0*u 1,u 1^2,0,0,0,0]

private def polar (u v : Vec k 2) : Vec k 7 :=
  ![2*u 0*v 0,u 0*v 1+v 0*u 1,2*u 1*v 1,0,0,0,0]

private def mixed (u z : Vec k 2) : Vec k 7 :=
  ![0,0,0,u 0*z 0,u 0*z 1,u 1*z 0,u 1*z 1]

private theorem sevenValues_span (W : Submodule k (Vec k 7))
    (contains : ∀ t, baseLineQuadraticValue t∈W) (y : Vec k 7) : y∈W := by
  let points : Vec (Vec k 4) 7 :=
    ![![1,0,0,0],![1,1,0,0],![0,1,0,0],![1,0,1,0],![1,0,0,1],![0,1,1,0],![0,1,0,1]]
  let a : Vec k 7 := ![y 0-y 1-y 3-y 4,y 1,y 2-y 1-y 5-y 6,y 3,y 4,y 5,y 6]
  have eq : y=∑ i,a i • baseLineQuadraticValue (points i) := by
    funext j
    fin_cases j <;> simp [a,points,baseLineQuadraticValue,Fin.sum_univ_succ]; ring
  rw [eq]
  exact W.sum_mem fun i _ ↦ W.smul_mem _ (contains (points i))

private theorem binaryColumns (U : Vec k 2 ≃ₗ[k] Vec k 2) (a b : k) :
    U ![a,b]=a • U ![1,0]+b • U ![0,1] := by
  rw [←map_smul,←map_smul,←map_add]
  congr 1
  funext i
  fin_cases i <;> simp

/-- Align the missing tensor over its field of definition. The distinguished
base vector is the third coordinate vector in the same frame. -/
theorem alignKernel (A : Vec k 7 →ₗ[k] Vec k 6) (u z : Vec k 2)
    (nu : u≠0) (nz : z≠0) (onto : Function.Surjective A)
    (ker : A.ker=k ∙ ![0,0,0,u 0*z 0,u 0*z 1,u 1*z 0,u 1*z 1]) :
    ∃ (B : Vec k 4 ≃ₗ[k] Vec k 4) (L : Vec k 6 ≃ₗ[k] Vec k 6),
      B ![0,0,1,0]=baseLineCoordinates k z ∧
        ∀ t, A (baseLineQuadraticValue (B t))=L (values t) := by
  obtain ⟨U,hu⟩ := firstColumn u nu
  obtain ⟨Z,hz⟩ := firstColumn z nz
  let v := U ![0,1]
  let w := Z ![0,1]
  let B := MovingEightRayFrame.block U Z
  have read (x : Vec k 4) : B x=![x 0*u 0+x 1*v 0,x 0*u 1+x 1*v 1,
      x 2*z 0+x 3*w 0,x 2*z 1+x 3*w 1] := by
    have head : front (n:=2) (m:=2) x=![x 0,x 1] := by funext i;fin_cases i <;> rfl
    have tail : back (m:=2) (n:=2) x=![x 2,x 3] := by funext i;fin_cases i <;> rfl
    change MovingEightRayFrame.block U Z x=_
    rw [MovingEightRayFrame.block_apply,head,tail,binaryColumns U (x 0) (x 1),binaryColumns Z (x 2) (x 3),hu,hz]
    funext i;fin_cases i <;> rfl
  let cols : Vec (Vec k 7) 6 := ![square u,polar u v,square v,mixed u w,mixed v z,mixed v w]
  let D : Vec k 6 →ₗ[k] Vec k 7 := (Matrix.of fun i j ↦ cols j i).mulVecLin
  have expansion (x : Vec k 4) : baseLineQuadraticValue (B x)=D (values x)+(x 0*x 2) • mixed u z := by
    rw [read]
    funext i
    fin_cases i <;> simp [D,cols,values,baseLineQuadraticValue,square,polar,mixed] <;> ring
  have killed : A (mixed u z)=0 := by
    change mixed u z∈A.ker
    rw [ker]
    exact Submodule.mem_span_singleton_self _
  let L := A.comp D
  have readOutput (x) : A (baseLineQuadraticValue (B x))=L (values x) := by
    rw [expansion,map_add,map_smul,killed,smul_zero,add_zero];rfl
  have surj : Function.Surjective L := by
    intro y
    obtain ⟨q,rfl⟩ := onto y
    apply sevenValues_span (L.range.comap A) _ q
    intro t
    obtain ⟨x,rfl⟩ := B.surjective t
    exact ⟨values x,(readOutput x).symm⟩
  let E := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr surj,surj⟩
  refine ⟨B,E,?_,readOutput⟩
  rw [read]
  simp [baseLineCoordinates]

/-- The six actual outputs and their residual cubic share one normal frame.
The coefficient of the pure cube is the residual value on a ground-field
generator of the geometric rank-one line. -/
theorem groundNormalForm [IsGalois k (Alg k)] [NeZero (2:k)] (grid : Finset k)
    (size : 2<grid.card) (H : NormalForms k 4 6) (line : singleLine H.geometricModel.base)
    (rankPoint : ∃ p≠0,H.geometricModel.mapValue p=0 ∧ (jacobian H.geometricModel.outputs p).rank=1) :
    ∃ (S : Vec k 4 ≃ₗ[k] Vec k 4) (L : Vec k 6 ≃ₗ[k] Vec k 6) (J : Vec k 4 →ₗ[k] Vec k 6)
      (c : Vec k 5), (∀ x,H.mapValue (S x)=L (values x)) ∧
      (∀ x,eval (S x) H.residual=dot (J x) (values x)+dot c (remainder x)) ∧
      let a := S ![0,0,1,0]
      a≠0 ∧ H.mapValue a=0 ∧ (jacobian H.outputs a).rank=1 ∧ c 1=eval a H.residual ∧
        ∀ p : Vec (Alg k) 4,(jacobian H.geometricModel.outputs p).rank≤1 →
          p∈(Alg k) ∙ extendVec (algebraMap k (Alg k)) a := by
  obtain ⟨T,A,u,z,nu,nz,onto,out,ker,na,za,ra,cover⟩ := sixOutput_groundMixedKernel grid size H line rankPoint
  obtain ⟨B,L,axis,coords⟩ := alignKernel A u z nu nz onto ker
  let S := B.trans T
  let G := linearPullback S.toLinearMap H.residual
  obtain ⟨J,c,form⟩ := cubicShear G (homogeneous_linearPullback _ H.cubic)
  have output x : H.mapValue (S x)=L (values x) := (out _).trans (coords x)
  have res x : eval (S x) H.residual=dot (J x) (values x)+dot c (remainder x) := by
    simpa only [G,eval_linearPullback,LinearEquiv.coe_toLinearMap] using form x
  have axis' : S ![0,0,1,0]=T (baseLineCoordinates k z) := congrArg T axis
  have coeff : eval (S ![0,0,1,0]) H.residual=c 1 := by
    simpa [values,remainder,dot,Fin.sum_univ_succ] using res ![0,0,1,0]
  refine ⟨S,L,J,c,output,res,?_⟩
  dsimp only
  rw [axis'] at coeff ⊢
  exact ⟨na,za,ra,coeff.symm,cover⟩

/-- For a presentation with ground-field free coordinates, the shear and the
two changes of basis give a single invertible frame for the original cubic.
Geometric vanishing on the rank-one axis eliminates the pure cube of its
third normal coordinate. -/
theorem polynomialFrame [IsGalois k (Alg k)] [NeZero (2:k)] (grid : Finset k)
    (size : 2<grid.card) (F : Poly k 10) (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4))
    (H : NormalForms k 4 6)
    (form : ∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual)
    (line : singleLine H.geometricModel.base)
    (rankPoint : ∃ p≠0,H.geometricModel.mapValue p=0 ∧ (jacobian H.geometricModel.outputs p).rank=1) :
    ∃ (E : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4)) (c : Vec k 5),
      (∀ a x,eval (E.symm (a,x)) F=dot a (values x)+dot c (remainder x)) ∧
      ((∀ p≠0,H.geometricModel.mapValue p=0 → (jacobian H.geometricModel.outputs p).rank=1 →
          eval p H.geometricModel.residual=0) → c 1=0) := by
  obtain ⟨S,L,J,c,out,res,_,_,_,coeff,cover⟩ := groundNormalForm grid size H line rankPoint
  let D := rankTwoDualFrame L
  let proj := LinearMap.snd k (Vec k 6) (Vec k 4)
  let U := (D.toLinearMap.comp (LinearMap.fst k (Vec k 6) (Vec k 4)-J.comp proj)).prod (S.toLinearMap.comp proj)
  have onto : Function.Surjective U := by
    rintro ⟨a,x⟩
    refine ⟨(D.symm a+J (S.symm x),S.symm x),?_⟩
    change (D (D.symm a+J (S.symm x)-J (S.symm x)),S (S.symm x))=(a,x)
    simp
  let B := LinearEquiv.ofBijective U ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr onto,onto⟩
  refine ⟨e.trans B.symm,c,fun a x ↦ ?_,?_⟩
  · change eval (e.symm (D (a-J x),S x)) F=_
    rw [form,out,res,rankTwoDualFrame_pair]
    change (a-J x) ⬝ᵥ (values x)+(J x ⬝ᵥ values x + c ⬝ᵥ remainder x)=a ⬝ᵥ values x+c ⬝ᵥ remainder x
    rw [sub_dotProduct];abel
  · intro van
    let a := S ![0,0,1,0]
    let φ := algebraMap k (Alg k)
    obtain ⟨p,np,hp,rp⟩ := rankPoint
    obtain ⟨d,hd⟩ := Submodule.mem_span_singleton.mp (cover p rp.le)
    have nd : d≠0 := fun h ↦ np (by simpa only [h,zero_smul] using hd.symm)
    have zero := van p np hp rp
    rw [←hd,H.geometricModel.cubic.eval_smul] at zero
    have v : eval (extendVec φ a) (geometric H.residual)=0 := (mul_eq_zero.mp zero).resolve_left (pow_ne_zero _ nd)
    exact coeff.trans ((map_eq_zero φ).mp ((MvPolynomial.map_eval φ a H.residual).trans v))

end DimensionGrowth.SixOutputMixedFrame
