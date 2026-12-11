/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryPresentation
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.NormalFrameGaloisDescent
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.GeometricSixPlanePullback
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.SixConjugatePairedRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryStrata
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryActiveProjective
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.SixOutputs.SixTernaryFullEndpoints
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.QuotientSingularComponents
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois
import Mathlib.Algebra.MvPolynomial.Funext

/-! The stable, empty-base and generically small branches of `Claim.geometricSingularPlane` descend
over the original ground field, including arbitrary linear pullbacks. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] {n t f : ℕ}

private theorem normalForms_ground_of_intrinsicPlane [CharZero k] {F : Poly k n}
    (M : NormalForms (Alg k) t f) (L : Vec (Alg k) n →ₗ[Alg k] Vec (Alg k) f × Vec (Alg k) t)
    (onto : Function.Surjective L)
    (form : ∀ x,eval x (geometric F)=dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 M.residual)
    (sing : ∀ x∈singularCone (geometric F),(L x).2=0) : ∃ H : NormalForms k t f,H.hasModel F := by
  apply normalForms_descend_of_stableKernel M L onto form
  intro σ U
  have stable (s : Alg k ≃ₐ[k] Alg k) (x : Vec (Alg k) n) (hx : x∈U) : extendVec s.toRingHom x∈U := by
    have h := M.singular_of_normalZero L form x hx
    apply sing
    refine ⟨(geometricAut_eval s F x).trans ((congrArg s h.1).trans s.map_zero),fun i ↦ ?_⟩
    have der : pderiv i (geometric F)=geometric (pderiv i F) := pderiv_map ..
    rw [der,geometricAut_eval,←der,h.2,map_zero]
  apply SetLike.coe_injective
  change extendVec (n:=n) σ.toRingHom '' (U:Set _)=(U:Set _)
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact stable σ x hx
  exact fun x hx ↦ ⟨extendVec σ.symm.toRingHom x,stable σ.symm x hx,funext fun i ↦ σ.apply_symm_apply (x i)⟩

/-- Empty geometric projective base forces the free plane to equal
the entire affine singular locus, even on a rectangular pullback. -/
theorem baseFreeNormal_groundModel [CharZero k] {F : Poly k n}
    (M : NormalForms (Alg k) t f) (model : M.hasModel (geometric F)) (base : M.base=∅) :
    ∃ H : NormalForms k t f,H.hasModel F := by
  obtain ⟨L,onto,form⟩ := model
  apply normalForms_ground_of_intrinsicPlane M L onto form
  intro x hx
  have van := M.outputZero_of_gradientZero L onto form x (funext hx.2)
  exact (M.baseFree_zeroFibre base ▸ (show (L x).2∈M.fiber 0 from van) : (L x).2∈({0} : Set (Vec (Alg k) t)))

private theorem activeSquare_groundModel [CharZero k] {F : Poly k n} (hom : F.IsHomogeneous 3) (c : Alg k)
    (l : Vec (Alg k) 3) (active : c≠0 ∨ l≠0) (model : (activeSquareNormal c l).hasModel (geometric F)) :
    ∃ H : NormalForms k 4 6,H.hasModel F := by
  let K := Alg k
  let M := activeSquareNormal c l
  obtain ⟨L,onto,form⟩ := model
  let E := splitEndpointCoordinates K 6 4
  let P := E.symm.toLinearMap.comp L
  have sur : Function.Surjective P := E.symm.surjective.comp onto
  obtain ⟨R,inv⟩ := P.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  have restore (y) : L (R y)=E y := by
    have read : P (R y)=y := DFunLike.congr_fun inv y
    exact (E.apply_symm_apply _).symm.trans (congrArg E read)
  let G := linearPullback R (geometric F)
  have values (y) : eval y G=dot (E y).1 (M.mapValue (E y).2)+eval (E y).2 M.residual := by
    rw [show G=_ from rfl,eval_linearPullback,form,restore]
  have orig : geometric F=linearPullback P G := MvPolynomial.funext fun x ↦ by
    rw [eval_linearPullback,values,show E (P x)=L x from E.apply_symm_apply _,form]
  apply normalForms_ground_of_intrinsicPlane M L onto form
  intro x hx
  have atP : P x∈singularCone G := by rwa [orig,singularCone_surjectivePullback P sur G] at hx
  have zero := activeSquare_singularNormal (homogeneous_linearPullback R (hom.map _)) c l active E values (P x) (funext atP.2)
  rwa [show E (P x)=L x from E.apply_symm_apply _] at zero

/-- An unused rational direction extends any six-ternary model to a
six-quaternary model on the same original variables. The additional
normal coordinate is independently surjective. -/
theorem sixTernary_appendVertex [CharZero k] {F : Poly k n} (enough : 10≤n)
    (M : NormalForms k 3 6) (model : M.hasModel F) : ∃ H : NormalForms k 4 6,H.hasModel F := by
  obtain ⟨L,onto,form⟩ := model
  have rk := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_prod,finrank_fin_fun,finrank_fin_fun,finrank_fin_fun] at rk
  obtain ⟨v,nz⟩ := (finrank_pos_iff_exists_ne_zero (R:=k) (M:=L.ker)).mp (by omega)
  have ne : (v:Vec k n)≠0 := fun h ↦ nz (Subtype.ext h)
  obtain ⟨j,nj⟩ : ∃ j,(v:Vec k n) j≠0 := by by_contra! h;exact ne (funext h)
  let T := (LinearMap.snd k (Vec k 6) (Vec k 3)).comp L
  let V : Vec k n →ₗ[k] Vec k 4 := LinearMap.pi (Fin.cons (α:=fun _ ↦ Vec k n →ₗ[k] k)
    (LinearMap.proj j) (fun i : Fin 3 ↦ (LinearMap.proj i).comp T))
  let P := ((LinearMap.fst k (Vec k 6) (Vec k 3)).comp L).prod V
  let J := (rename (R:=k) (Fin.succ : Fin 3 → Fin 4)).toLinearMap
  let H : NormalForms k 4 6 := ⟨fun i ↦ J (M.outputs i),fun i ↦ (M.quadratic i).rename_isHomogeneous,
    M.independent.map' J (LinearMap.ker_eq_bot.mpr (rename_injective _ (Fin.succ_injective 3))),
    J M.residual,M.cubic.rename_isHomogeneous⟩
  refine ⟨H,P,?_,fun y ↦ ?_⟩
  · rintro ⟨a,w⟩
    obtain ⟨y,hy⟩ := onto (a,Fin.tail w)
    let α := (w 0-y j)/(v:Vec k n) j
    let z := y+α • (v:Vec k n)
    have same : L z=(a,Fin.tail w) := by rw [show z=_ from rfl,map_add,map_smul,LinearMap.mem_ker.mp v.property,smul_zero,add_zero,hy]
    refine ⟨z,Prod.ext (show (L z).1=a from congrArg Prod.fst same) (funext fun i ↦ ?_)⟩
    cases i using Fin.cases with
    | zero =>
      change y j+α*(v:Vec k n) j=w 0
      rw [show α*(v:Vec k n) j=w 0-y j from div_mul_cancel₀ _ nj];ring
    | succ i => exact congrFun (congrArg Prod.snd same) i
  · have val (Q : Poly k 3) : eval (V y) (J Q)=eval (L y).2 Q := by rw [show J Q=rename Fin.succ Q from rfl,eval_rename];rfl
    change eval y F=dot (L y).1 (fun i ↦ eval (V y) (J (M.outputs i)))+eval (V y) (J M.residual)
    simp only [val]
    exact form y

/-- All geometrically nongenerically-finite six-quaternary systems
over a number field have an actual six-quaternary ground presentation.
The zero residual and both active residuals are included. -/
theorem sixQuaternary_geometricSmallImage_groundModel [CharZero k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (M : NormalForms (Alg k) 4 6) (model : M.hasModel (geometric F)) (small : ¬M.genericallyFinite) :
    ∃ H : NormalForms k 4 6,H.hasModel F := by
  rcases sixQuaternary_smallImage_cases M model small with ternary|active
  · obtain ⟨N,has⟩ := ternary
    obtain ⟨H,present⟩ := baseFreeNormal_groundModel N has (sixTernary_base_empty N)
    obtain ⟨L,onto,_⟩ := model
    have en := LinearMap.finrank_le_finrank_of_surjective onto
    simp only [finrank_prod,finrank_fin_fun] at en
    exact sixTernary_appendVertex (by omega) H present
  obtain ⟨_,present,c,l,ac,rfl⟩ := quaternaryTernaryActive_normal active
  exact activeSquare_groundModel hom c l ac present

/-- A genuinely moving free plane of a generically finite model with a
nonempty geometric base. Its displacement is tested by the actual Galois
action on the original coordinates. -/
def movingSixQuaternaryPlane (F : Poly k n) : Prop :=
  ∃ (M : NormalForms (Alg k) 4 6) (L : Vec (Alg k) n →ₗ[Alg k] Vec (Alg k) 6 × Vec (Alg k) 4),
    Function.Surjective L ∧ (∀ x,eval x (geometric F)=dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 M.residual) ∧
    M.base.Nonempty ∧ M.genericallyFinite ∧ ∃ σ : Alg k ≃ₐ[k] Alg k,
      let U := ((LinearMap.snd (Alg k) (Vec (Alg k) 6) (Vec (Alg k) 4)).comp L).ker
      geometricPlaneAction n σ U≠U

/-- The `Claim.descendedSingularPlane` bound now counts the whole complementary family at the original
height over any fixed number field. -/
theorem sixQuaternary_unmoved_sharp (ground : Claim.descendedSingularPlane)
    (K : Type) [Field K] [NumberField K] (n : ℕ) :
    sharp K n (fun F _ ↦ geomNormal F 4 6 (fun _ ↦ True) ∧ ¬movingSixQuaternaryPlane F) := by
  obtain ⟨C,pos,count⟩ := ground K n
  refine ⟨C,pos,?_⟩
  rintro F geo B high ⟨⟨M,model,_⟩,stays⟩
  apply count F geo B high
  by_cases small : M.genericallyFinite
  swap
  · exact sixQuaternary_geometricSmallImage_groundModel geo.1 M model small
  rcases M.base.eq_empty_or_nonempty with empty|nonempty
  · exact baseFreeNormal_groundModel M model empty
  obtain ⟨L,onto,form⟩ := model
  apply normalForms_descend_of_stableKernel M L onto form
  intro σ U
  by_contra moved
  exact stays ⟨M,L,onto,form,nonempty,small,σ,moved⟩

/-- Only the moving generically-finite branch still requires an
estimate from conjugate-plane geometry or nonsplit orthogonality. -/
theorem geometricSingularPlane_of_movingPlanes (ground : Claim.descendedSingularPlane)
    (moving : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),sharp K n (fun F _ ↦ movingSixQuaternaryPlane F)) :
    Claim.geometricSingularPlane := by
  intro K _ _ n
  obtain ⟨C,pos,stable⟩ := sixQuaternary_unmoved_sharp ground K n
  obtain ⟨D,positive,other⟩ := moving K n
  refine ⟨max C D,pos.trans_le (le_max_left ..),fun F geo B two model ↦ ?_⟩
  by_cases moved : movingSixQuaternaryPlane F
  · obtain ⟨finite,cap⟩ := other F geo B two moved
    exact ⟨finite,cap.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (by linarith) _))⟩
  obtain ⟨finite,cap⟩ := stable F geo B two ⟨model,moved⟩
  exact ⟨finite,cap.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg (by linarith) _))⟩

/-- Arithmetic data available for the remaining `Claim.geometricSingularPlane` count. These refer to
the original cubic, its actual rational quotient by the vertex, the pair of
geometric free planes on that quotient and the five ground-field polars. -/
def conjugatePolarQuotient (F : Poly k n) : Prop :=
  ∃ (G : Poly k 10) (Q : Vec k n →ₗ[k] Vec k 10),Function.Surjective Q ∧ (Q.ker:Set _)=vertex F ∧
    F=linearPullback Q G ∧ geoForm 3 G ∧ ∃ (A : Endpoint k 10 6 4) (indep : LinearIndependent (Alg k) A.H)
      (σ : Alg k ≃ₐ[k] Alg k) (I D : Submodule k (Vec k 10)) (π : Vec k 10 →ₗ[k] Vec k 3)
      (u : Fin 5 → Vec k 10) (N : NormalForms k 3 5),let U := geometricEndpointFreePlane A
      let V := geometricPlaneAction 10 σ U
      A.F=G ∧ (endpointNormalForms A indep).genericallyFinite ∧ U≠V ∧ baseSpace I=U⊓V ∧ baseSpace D=U⊔V ∧
      finrank k I=5 ∧ finrank k D=7 ∧ Function.Surjective π ∧ π.ker=D ∧ Submodule.span k (Set.range u)=I ∧
      (∀ i,polar G (u i)=linearPullback π (N.outputs i)) ∧ N.geometricModel.base.Subsingleton ∧
      A.openSet={x | ∃ i,eval x (geometric (polar G (u i)))≠0} ∧ complexity A.openSet 10 ∧
      codimAtLeast A.openSetᶜ 2 ∧ (∀ z∈A.normalOpen,(fun j ↦ eval z (A.H j))≠0) ∧
      ∀ h l,dimAtMost ((A.reduced h l true).domain 0) 3

/-- Every moving original model gives all the arithmetic data on the
same rational quotient and the same masked geometric endpoint. -/
theorem movingSixQuaternaryPlane_polarQuotient [CharZero k] {F : Poly k n} (geo : geoForm 3 F)
    (moved : movingSixQuaternaryPlane F) : conjugatePolarQuotient F := by
  obtain ⟨M,L,onto,form,_,gen,τ,nz⟩ := moved
  let K := Alg k
  obtain ⟨_,G,Q,C,sur,vertexQ,eq,geoG,factors,values⟩ := sixQuaternary_geometricVertexQuotient geo M gen L onto form
  let T := (Q.toMatrix'.map (algebraMap k K)).mulVecLin
  let U := ((LinearMap.snd K (Vec K 6) (Vec K 4)).comp L).ker
  let E : Endpoint k 10 6 4 := ⟨G,Set.univ,Set.univ,C,M.outputs,M.quadratic,M.residual,M.cubic,
    fun _ ↦ Iff.rfl,fun _ _ ↦ Iff.rfl,values⟩
  let W := geometricEndpointFreePlane E
  have pre : U=W.comap T := by ext x;change (L x).2=0 ↔ (C (T x)).2=0;rw [factors]
  have moving : geometricPlaneAction 10 τ W≠W := by
    intro same
    apply nz
    change geometricPlaneAction n τ U=U
    rw [pre,geometricPlaneAction_rationalPreimage,same]
  obtain ⟨σ,I,D,π,u,N,different,hi,hd,ri,rd,full,ker,span,pol,small,cut⟩ :=
    sixQuaternary_movingPolars E M.independent gen ⟨τ,moving⟩
  have free (i) : extendVec (algebraMap k K) (u i)∈W := by
    have ui : u i∈I := span ▸ Submodule.subset_span (Set.mem_range_self i)
    have mem : extendVec (algebraMap k K) (u i)∈baseSpace I := Submodule.subset_span ⟨_,ui,rfl⟩
    rw [hi] at mem;exact mem.1
  obtain ⟨A,eqF,eqFrame,out,res,op,cx,normal⟩ := sixQuaternary_polarEndpointMask E u free
  have ai : LinearIndependent K A.H := out ▸ (show LinearIndependent K E.H from M.independent)
  have sameU : geometricEndpointFreePlane A=W := congrArg
    (fun S : Vec K 10 ≃ₗ[K] Vec K 6 × Vec K 4 ↦ ((LinearMap.snd K (Vec K 6) (Vec K 4)).comp S.toLinearMap).ker) eqFrame
  have extN {X Y : NormalForms K 4 6} (outs : X.outputs=Y.outputs) (rs : X.residual=Y.residual) : X=Y := by
    cases X;cases Y;congr
  have sameM : endpointNormalForms A ai=M := extN out res
  have mask : A.openSetᶜ={x : Vec K 10 | ∀ i,eval x (geometric (polar E.F (u i)))=0} := by
    ext x
    rw [op]
    change (¬∃ i,eval x (geometric (polar E.F (u i)))≠0) ↔ ∀ i,eval x (geometric (polar E.F (u i)))=0
    simp
  refine ⟨G,Q,sur,vertexQ,eq,geoG,A,ai,σ,I,D,π,u,N,eqF,?_,?_,?_,?_,ri,rd,full,ker,span,pol,small,op,cx,mask ▸ cut,?_,?_⟩
  · rw [sameM];exact gen
  · rw [sameU];exact different
  · rw [sameU];exact hi
  · rw [sameU];exact hd
  · intro z hz;rw [out];exact normal z hz
  apply sixQuaternary_polarPairDimension A π u N full
  · rw [sameU,ker,hd];exact le_sup_left
  · rw [sameU];exact free
  · rw [eqF];exact pol
  · rw [eqF];exact op

/-- The point bound for a geometric singular plane needs the original-height estimate only for the
explicit ground-field polar quotient with its vertex and both endpoint masks. -/
theorem geometricSingularPlane_of_polarQuotients (ground : Claim.descendedSingularPlane)
    (count : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),sharp K n (fun F _ ↦ conjugatePolarQuotient F)) :
    Claim.geometricSingularPlane := by
  apply geometricSingularPlane_of_movingPlanes ground
  intro K _ _ n
  obtain ⟨C,pos,all⟩ := count K n
  exact ⟨C,pos,fun F geo B high moved ↦ all F geo B high (movingSixQuaternaryPlane_polarQuotient geo moved)⟩

end DimensionGrowth
