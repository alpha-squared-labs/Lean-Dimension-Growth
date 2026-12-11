/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointCommonConjugateCore
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseConjugateDirections
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseSingularPlanes
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.ConjugateSixPlanePolars
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.SixConjugateSingleBounds
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineSingularPlanes
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ContainedLinearSpaces
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! In ten effective variables with generically finite normal system, a moving
singular free plane has exactly two Galois conjugates. Their intersection
and their span descend to the original field. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

private theorem quadricSection_sixPlanes {k : Type} [Field k] [Infinite k] {n : ℕ}
    (Q : Poly k n) (hom : Q.IsHomogeneous 2) (D : Submodule k (Vec k n)) (rk : finrank k D=7)
    (proper : ∃ x∈D, eval x Q≠0) :
    let A := {U : Submodule k (Vec k n) | finrank k U=6 ∧ U≤D ∧ ∀ x∈U, eval x Q=0}
    A.Finite ∧ A.ncard≤2 := by
  intro A
  let T := (finBasisOfFinrankEq k D rk).equivFun.symm
  let J := D.subtype.comp T.toLinearMap
  have inj : Function.Injective J := D.subtype_injective.comp T.injective
  have im : LinearMap.range J=D := by
    rw [show J=D.subtype.comp T.toLinearMap from rfl,LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr T.surjective),Submodule.range_subtype]
  let G := linearPullback J Q
  have nz : G≠0 := by
    intro zero
    obtain ⟨x,hx,ne⟩ := proper
    obtain ⟨y,rfl⟩ := im.ge hx
    exact ne ((eval_linearPullback J y Q).symm.trans (by rw [show linearPullback J Q=0 from zero,map_zero]))
  obtain ⟨fin,size⟩ := containedHyperplanes_count (d:=5) (homogeneous_linearPullback J hom) nz (by decide)
  let S := {W : Submodule k (Vec k 7) | finrank k W=6 ∧ ∀ y∈W,eval y G=0}
  let push (W : Submodule k (Vec k 7)) := W.map J
  have sub : A⊆push '' S := by
    rintro W ⟨dim,inside,zero⟩
    have eq : (W.comap J).map J=W := Submodule.map_comap_eq_of_le (inside.trans im.ge)
    have rk' := (Submodule.equivMapOfInjective J inj (W.comap J)).finrank_eq
    exact ⟨W.comap J,⟨rk'.trans ((congrArg (fun H : Submodule k (Vec k n) ↦ finrank k H) eq).trans dim),
      fun x hx ↦ (eval_linearPullback J x Q).trans (zero _ hx)⟩,eq⟩
  have finite : (push '' S).Finite := fin.image push
  exact ⟨finite.subset sub,((Set.ncard_le_ncard sub finite).trans (Set.ncard_image_le fin)).trans size⟩

/-- A generically finite geometric six-output endpoint in
its ten effective coordinates has either one free plane in the Galois orbit
or exactly two. In the latter case their actual five-dimensional
intersection and seven-dimensional span have ground-field models. -/
theorem sixQuaternary_conjugatePair {k : Type} [Field k] [IsGalois k (Alg k)] [NeZero (2:Alg k)]
    (E : Endpoint k 10 6 4) (indep : LinearIndependent (Alg k) E.H)
    (gen : (endpointNormalForms E indep).genericallyFinite) :
    let U := geometricEndpointFreePlane E
    (∀ τ : Alg k ≃ₐ[k] Alg k,geometricPlaneAction 10 τ U=U) ∨
      ∃ σ : Alg k ≃ₐ[k] Alg k,let V := geometricPlaneAction 10 σ U
        U≠V ∧ (∀ τ : Alg k ≃ₐ[k] Alg k,geometricPlaneAction 10 τ U=U ∨ geometricPlaneAction 10 τ U=V) ∧
          ∃ I D : Submodule k (Vec k 10),baseSpace I=U⊓V ∧ baseSpace D=U⊔V ∧ finrank k I=5 ∧ finrank k D=7 := by
  classical
  intro U
  let K := Alg k
  let M := endpointNormalForms E indep
  let P (σ : K ≃ₐ[k] K) := geometricPlaneAction 10 σ U
  have rkU : finrank K U=6 := endpointFramePlane_finrank E.frame
  have rkP (σ) : finrank K (P σ)=6 := (geometricPlaneAction_finrank σ U).trans rkU
  have eqn : M.hasModel (geometric E.F) := ⟨E.frame.toLinearMap,E.frame.surjective,E.eqn⟩
  have uSing : (U:Set _)⊆singularCone (geometric E.F) := fun x hx ↦ M.singular_of_normalZero E.frame.toLinearMap E.eqn x hx
  have pSing (σ) : (P σ:Set _)⊆singularCone (geometric E.F) := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨zero,ds⟩ := uSing hx
    refine ⟨(geometricAut_eval σ E.F x).trans ((congrArg σ zero).trans σ.map_zero),fun i ↦ ?_⟩
    have der : pderiv i (geometric E.F)=geometric (pderiv i E.F) := pderiv_map ..
    change eval (extendVec σ.toRingHom x) (pderiv i (geometric E.F))=0
    rw [der,geometricAut_eval,←der,ds,map_zero]
  by_cases stable : ∀ τ,P τ=U
  · exact Or.inl stable
  right
  obtain ⟨v,line⟩ := sixQuaternary_conjugateNormalLine E indep (NeZero.ne _)
  have norm (τ : K ≃ₐ[k] K) (x) (hx : x∈P τ) : (E.frame x).2∈K ∙ v := line τ ⟨x,hx,rfl⟩
  obtain ⟨σ,span⟩ := endpointConjugates_of_commonNormalLine E v norm
  let V := P σ
  let D := U⊔V
  have distinct : U≠V := by
    intro same
    apply stable
    intro τ
    apply Submodule.eq_of_le_of_finrank_le _ ((rkP τ) ▸ rkU.le)
    have h := span τ
    change P τ≤U⊔V at h
    simpa only [←same,sup_idem] using h
  let N := endpointNormalProjection E
  have surN : Function.Surjective N := fun t ↦ ⟨E.frame.symm (0,t),congrArg Prod.snd (E.frame.apply_symm_apply (0,t))⟩
  have small : D≤(K ∙ v).comap N := by
    refine sup_le (fun x hx ↦ ?_) (fun x hx ↦ norm σ x hx)
    change N x∈K ∙ v
    rw [show N x=0 from hx];exact Submodule.zero_mem _
  have one : finrank K (K ∙ v)≤1 := (finrank_span_le_card _).trans (by simp)
  have rankN : finrank K N.ker=6 := rkU
  have tmp := quotientComap_finrank N surN (K ∙ v)
  have cap := Submodule.finrank_mono small
  change finrank K (K ∙ v)+finrank K N.ker=finrank K ((K ∙ v).comap N) at tmp
  change finrank K D≤finrank K ((K ∙ v).comap N) at cap
  have nle : ¬ U≤V := fun h ↦ distinct (Submodule.eq_of_le_of_finrank_le h ((rkP σ).trans rkU.symm).le)
  have lt : (U⊓V : Submodule K _) < U := lt_of_le_of_ne inf_le_left (fun eq ↦ nle (eq ▸ inf_le_right))
  have upper := Submodule.finrank_lt_finrank_of_lt lt
  have ranks := Submodule.finrank_sup_add_finrank_inf_eq U V
  change finrank K D+finrank K (U⊓V : Submodule K _)=finrank K U+finrank K (P σ) at ranks
  rw [rkU,rkP] at ranks
  have ri : finrank K (U⊓V : Submodule K _)=5 := by omega
  have rd : finrank K D=7 := by omega
  have dimension : affineDim (singularCone (geometric E.F))=(6:ℕ) := by
    rcases M.base.finite_or_infinite with fin|inf
    · exact (M.finiteBase_singularPlanes eqn gen fin (by decide)).1
    exact (sixQuaternary_infiniteBase_singularPlanes M eqn inf).1
  have notSing : ¬(D:Set _)⊆singularCone (geometric E.F) := by
    intro h
    have d := affineDim_mono h
    rw [subspace_affineDim,rd,dimension] at d
    norm_num at d
  obtain ⟨x,hx,bad⟩ := Set.not_subset.mp notSing
  have van := (endpointSumOfFreePlanes E U V (geometricEndpointFreePlane_laws E)
    (endpointPlaneLaws_conjugate E U (geometricEndpointFreePlane_laws E) σ) (NeZero.ne _)).1 x hx
  obtain ⟨j,nz⟩ : ∃ j,eval x (pderiv j (geometric E.F))≠0 := by by_contra! all;exact bad ⟨van,all⟩
  let Q := pderiv j (geometric E.F)
  let A := {W : Submodule K (Vec K 10) | finrank K W=6 ∧ W≤D ∧ ∀ x∈W,eval x Q=0}
  obtain ⟨finite,card⟩ := quadricSection_sixPlanes Q (endpoint_geometricHomogeneous E).pderiv D rd ⟨x,hx,nz⟩
  have uA : U∈A := ⟨rkU,le_sup_left,fun y hy ↦ (uSing hy).2 j⟩
  have pA (τ) : P τ∈A := ⟨rkP τ,span τ,fun y hy ↦ (pSing τ hy).2 j⟩
  have contains : ({U,V} : Set _)⊆A := Set.insert_subset uA (Set.singleton_subset_iff.mpr (pA σ))
  have eq : ({U,V} : Set _)=A := Set.eq_of_subset_of_ncard_le contains ((Set.ncard_pair distinct) ▸ card) finite
  have orbit (τ) : P τ=U ∨ P τ=V := by
    have mem : P τ∈({U,V} : Set _) := eq ▸ pA τ
    exact mem
  have images (τ : K ≃ₐ[k] K) : extendVec (n:=10) τ.toRingHom '' (U:Set _)=(U:Set _) ∨
      extendVec (n:=10) τ.toRingHom '' (U:Set _)=(V:Set _) := by
    change (P τ:Set (Vec K 10))=(U:Set (Vec K 10)) ∨ (P τ:Set (Vec K 10))=(V:Set (Vec K 10))
    exact (orbit τ).imp (congrArg (fun W : Submodule K (Vec K 10) ↦ (W:Set (Vec K 10))))
      (congrArg (fun W : Submodule K (Vec K 10) ↦ (W:Set (Vec K 10))))
  obtain ⟨hi,hd⟩ := conjugatePlanes_descend U V distinct images ⟨σ,rfl⟩
  refine ⟨σ,distinct,orbit,_,_,hi,hd,?_,?_⟩
  · rw [←baseSpace_finrank,hi,ri]
  · rw [←baseSpace_finrank,hd];exact rd

/-- The derivatives from the intersection of a genuinely moving pair.
They cut out a locus of codimension at least two in the actual ten
geometric coordinates and have at most one common projective point
in the three coordinates of the ground-field quotient. -/
theorem sixQuaternary_movingPolars {k : Type} [Field k] [IsGalois k (Alg k)] [NeZero (2:Alg k)]
    (E : Endpoint k 10 6 4) (indep : LinearIndependent (Alg k) E.H)
    (gen : (endpointNormalForms E indep).genericallyFinite)
    (moved : ∃ τ : Alg k ≃ₐ[k] Alg k,geometricPlaneAction 10 τ (geometricEndpointFreePlane E)≠geometricEndpointFreePlane E) :
    let U := geometricEndpointFreePlane E
    ∃ (σ : Alg k ≃ₐ[k] Alg k) (I D : Submodule k (Vec k 10)) (π : Vec k 10 →ₗ[k] Vec k 3)
      (u : Fin 5 → Vec k 10) (M : NormalForms k 3 5),let V := geometricPlaneAction 10 σ U
      U≠V ∧ baseSpace I=U⊓V ∧ baseSpace D=U⊔V ∧ finrank k I=5 ∧ finrank k D=7 ∧
        Function.Surjective π ∧ π.ker=D ∧ Submodule.span k (Set.range u)=I ∧
        (∀ i,polar E.F (u i)=linearPullback π (M.outputs i)) ∧ M.geometricModel.base.Subsingleton ∧
        codimAtLeast {x : Vec (Alg k) 10 | ∀ i,eval x (geometric (polar E.F (u i)))=0} 2 := by
  intro U
  rcases sixQuaternary_conjugatePair E indep gen with stable|⟨σ,distinct,orbit,I,D,hi,hd,ri,rd⟩
  · obtain ⟨τ,nz⟩ := moved
    exact (nz (stable τ)).elim
  have core : baseSpace I≤endpointGaloisCore E := by
    rw [hi]
    apply le_iInf
    intro τ
    rcases orbit τ with eq|eq
    · rw [eq];exact inf_le_left
    · rw [eq];exact inf_le_right
  have hull : baseSpace D≤endpointGaloisHull E := by
    rw [hd]
    exact sup_le (endpointGaloisHull_contains E) (le_iSup (fun τ ↦ geometricPlaneAction 10 τ U) σ)
  obtain ⟨π,u,M,data⟩ := sixQuaternary_corePolars E indep I D ri rd core hull
  exact ⟨σ,I,D,π,u,M,distinct,hi,hd,ri,rd,data⟩

/-- At a moving pair the geometric presentation itself supplies
an endpoint on the ground-field derivative open of complexity ten. Its
complement in the original coordinates has codimension at least two. -/
theorem sixQuaternary_movingEndpointOpen {k : Type} [Field k] [IsGalois k (Alg k)] [NeZero (2:Alg k)]
    (E : Endpoint k 10 6 4) (indep : LinearIndependent (Alg k) E.H)
    (gen : (endpointNormalForms E indep).genericallyFinite)
    (moved : ∃ τ : Alg k ≃ₐ[k] Alg k,geometricPlaneAction 10 τ (geometricEndpointFreePlane E)≠geometricEndpointFreePlane E) :
    ∃ A : Endpoint k 10 6 4,A.F=E.F ∧ A.frame=E.frame ∧ A.H=E.H ∧ A.G=E.G ∧
      complexity A.openSet 10 ∧ codimAtLeast A.openSetᶜ 2 ∧
      ∀ z∈A.normalOpen,(fun j ↦ eval z (E.H j))≠0 := by
  obtain ⟨σ,I,D,π,u,M,_,hi,_,_,_,_,_,span,_,_,cut⟩ := sixQuaternary_movingPolars E indep gen moved
  have free (i) : extendVec (algebraMap k (Alg k)) (u i)∈geometricEndpointFreePlane E := by
    have mem : u i∈I := span ▸ Submodule.subset_span (Set.mem_range_self i)
    have ext : extendVec (algebraMap k (Alg k)) (u i)∈baseSpace I := Submodule.subset_span ⟨u i,mem,rfl⟩
    rw [hi] at ext
    exact ext.1
  obtain ⟨A,eq,frame,out,res,mask,cx,nonzero⟩ := sixQuaternary_polarEndpointMask E u free
  refine ⟨A,eq,frame,out,res,cx,?_,nonzero⟩
  have complement : A.openSetᶜ={x : Vec (Alg k) 10 | ∀ i,eval x (geometric (polar E.F (u i)))=0} := by
    ext x
    rw [mask]
    change (¬∃ i,eval x (geometric (polar E.F (u i)))≠0) ↔ _
    simp
  exact complement ▸ cut

/-- Over every odd finite ground field, the actual masked single
transform at a moving pair is bounded by C*q^7. Off a
set of frequency codimension at least two it vanishes. The endpoint
open is fixed before the additive character or frequency is chosen. -/
theorem sixQuaternary_movingSingle :
    ∃ (C : ℝ) (b : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k],ringChar k≠2 →
      ∀ (E : Endpoint k 10 6 4) (indep : LinearIndependent (Alg k) E.H),
      (endpointNormalForms E indep).genericallyFinite →
      (∃ τ : Alg k ≃ₐ[k] Alg k,geometricPlaneAction 10 τ (geometricEndpointFreePlane E)≠geometricEndpointFreePlane E) →
      ∃ A : Endpoint k 10 6 4,A.F=E.F ∧ A.frame=E.frame ∧ A.H=E.H ∧ A.G=E.G ∧
        complexity A.openSet 10 ∧ codimAtLeast A.openSetᶜ 2 ∧
        (∀ z∈A.normalOpen,(fun j ↦ eval z (E.H j))≠0) ∧
        ∀ ψ : AddChar k ℂ,ψ≠1 → ∃ S : Set (Vec (Alg k) 10),complexity S b ∧ codimAtLeast S 2 ∧
          ∀ l,‖A.original ψ 0 l false‖≤C*residueSize k^7 ∧ (¬geomGrid S l → A.original ψ 0 l false=0) := by
  obtain ⟨C,b,pos,bound⟩ := sixQuaternary_nonzeroMask_single 10
  refine ⟨C,b,pos,?_⟩
  intro k _ _ odd E indep gen moved
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
  obtain ⟨A,f,frame,hs,gr,cx,cut,normal⟩ := sixQuaternary_movingEndpointOpen E indep gen moved
  refine ⟨A,f,frame,hs,gr,cx,cut,normal,?_⟩
  intro ψ nt
  have ai : LinearIndependent (Alg k) A.H := hs ▸ indep
  have nz (z) (hz : z∈A.normalOpen) : (fun j ↦ eval z (A.H j))≠0 := hs ▸ normal z hz
  exact bound k odd A ai cx nz ψ nt

/-- The two-element orbit and descended flags in the ten original coordinates
of a cubic given over the ground field. The presentation itself may be
defined only over the algebraic closure. -/
theorem sixQuaternary_movingFlag {k : Type} [Field k] [IsGalois k (Alg k)] [NeZero (2:Alg k)]
    {F : Poly k 10} (M : NormalForms (Alg k) 4 6)
    (L : Vec (Alg k) 10 →ₗ[Alg k] Vec (Alg k) 6 × Vec (Alg k) 4) (onto : Function.Surjective L)
    (form : ∀ x,eval x (geometric F)=dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 M.residual)
    (gen : M.genericallyFinite) :
    let U := ((LinearMap.snd (Alg k) (Vec (Alg k) 6) (Vec (Alg k) 4)).comp L).ker
    (∃ τ : Alg k ≃ₐ[k] Alg k,geometricPlaneAction 10 τ U≠U) →
      ∃ σ : Alg k ≃ₐ[k] Alg k,let V := geometricPlaneAction 10 σ U
        U≠V ∧ (∀ τ : Alg k ≃ₐ[k] Alg k,geometricPlaneAction 10 τ U=U ∨ geometricPlaneAction 10 τ U=V) ∧
          ∃ I D : Submodule k (Vec k 10),baseSpace I=U⊓V ∧ baseSpace D=U⊔V ∧ finrank k I=5 ∧ finrank k D=7 := by
  intro U moved
  have dims : finrank (Alg k) (Vec (Alg k) 10)=finrank (Alg k) (Vec (Alg k) 6 × Vec (Alg k) 4) := by
    rw [finrank_prod,finrank_fin_fun,finrank_fin_fun,finrank_fin_fun]
  let T := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr onto,onto⟩
  let E : Endpoint k 10 6 4 := ⟨F,Set.univ,Set.univ,T,M.outputs,M.quadratic,M.residual,M.cubic,
    fun _ ↦ Iff.rfl,fun _ _ ↦ Iff.rfl,form⟩
  rcases sixQuaternary_conjugatePair E M.independent gen with stable|pair
  · obtain ⟨τ,diff⟩ := moved
    exact (diff (stable τ)).elim
  exact pair

end DimensionGrowth
