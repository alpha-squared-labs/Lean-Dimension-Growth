/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineBaseDifferential
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointConjugateNormalRank
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryActiveRationalFrame
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.ResidualSystems.SingleLineSplitNonopposite
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineRationalFrames
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricRanks
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! A single base line on which the transverse Jacobian has rank two
everywhere forces the free plane to descend. -/
public noncomputable section
open Module MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth

/-- A binary pencil cannot have rank two at every projective parameter
if all its images lie in the same two-dimensional output space. -/
private theorem transversePencil_image_obstruction {k : Type} [Field k] [IsAlgClosed k]
    {f : ℕ} {M : NormalForms k 4 f} (D : QuaternaryBaseFrame M)
    (J : Submodule k (Vec k f)) (dim : finrank k J=2)
    (into : ∀ z x,D.transverse z x∈J)
    (inj : ∀ z : Vec k 2,z≠0 → Function.Injective (D.transverse z)) : False := by
  let u : Vec k 2 := ![1,0]
  let v : Vec k 2 := ![0,1]
  let A := (D.transverse u).codRestrict J (into u)
  let B := (D.transverse v).codRestrict J (into v)
  have nu : u≠0 := fun h ↦ one_ne_zero (congrFun h 0)
  have ia : Function.Injective A := fun x y h ↦ inj u nu (congrArg Subtype.val h)
  let e := LinearEquiv.ofBijective A ⟨ia,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ((finrank_fin_fun k).trans dim.symm)).mp ia⟩
  let T : Module.End k (Vec k 2) := e.symm.toLinearMap.comp B
  obtain ⟨μ,hμ⟩ := T.exists_eigenvalue
  obtain ⟨x,hx⟩ := hμ.exists_hasEigenvector
  have eq : D.transverse v x=μ • D.transverse u x := by
    have ev : e.symm (B x)=μ • x := hx.apply_eq_smul
    exact congrArg Subtype.val (by simpa only [e.apply_symm_apply,map_smul] using congrArg e ev :
      B x=μ • e x)
  have nz : v-μ • u≠0 := by
    intro h
    have h₁ := congrFun h 1
    simp [v,u] at h₁
  apply hx.2
  apply inj (v-μ • u) nz
  rw [map_zero,D.transverse_apply,map_sub,map_smul,←D.transverse_apply,←D.transverse_apply,eq,sub_self]

/-- The variation bound for a conjugate free plane forces its projection
to vanish whenever the Jacobian has rank two at all nonzero base points. -/
theorem singleLine_unramified_freePlane_stable {k : Type} [Field k] {n f : ℕ}
    (E : Endpoint k n f 4) (li : LinearIndependent (Alg k) E.H)
    (line : singleLine (endpointNormalForms E li).base) (two : (2:Alg k)≠0)
    (full : ∀ p : Vec (Alg k) 4,p≠0 → (endpointNormalForms E li).mapValue p=0 →
      2≤(jacobian E.H p).rank) (σ : Alg k ≃ₐ[k] Alg k) :
    geometricPlaneAction n σ (geometricEndpointFreePlane E)=geometricEndpointFreePlane E := by
  let K := Alg k
  let : NeZero (2:K) := ⟨two⟩
  let M := endpointNormalForms E li
  let V := geometricPlaneAction n σ (geometricEndpointFreePlane E)
  let Z := V.map (endpointNormalProjection E)
  obtain ⟨U,dim,fibre⟩ := normalForms_singleLine_zeroFiber M line
  have base (p) : M.mapValue p=0 ↔ p∈U := Set.ext_iff.mp fibre p
  have sub : Z≤U := by
    rintro _ ⟨x,hx,rfl⟩
    exact (base _).mp (funext (endpointConjugate_normalZero E two σ x hx))
  obtain ⟨J,size,variation⟩ := endpointConjugate_variationRank E two σ
  change finrank (Alg k) J≤finrank (Alg k) Z at size
  have ranges (p : Vec K 4) (hp : p∈Z) : (jacobian M.outputs p).mulVecLin.range≤J := by
    rintro _ ⟨x,rfl⟩
    have val : M.mapValue (x+p)-M.mapValue x=(jacobian M.outputs p).mulVecLin x := by
      funext i
      change eval (x+p) (M.outputs i)-eval x (M.outputs i)=(jacobian M.outputs p).row i ⬝ᵥ x
      rw [quadric_normalIncrement (M.quadratic i),show eval p (M.outputs i)=0 from congrFun ((base p).mpr (sub hp)) i,
        M.jacobian_quadric_row]
      ring
    exact val ▸ variation p hp x
  have trivial : Z=⊥ := by
    by_contra nonzero
    obtain ⟨p,hp,np⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nonzero
    have rk := (full p np ((base p).mpr (sub hp))).trans
      ((finrank_range_mulVecLin (jacobian M.outputs p)).symm.le.trans (Submodule.finrank_mono (ranges p hp)))
    have le := (Submodule.finrank_mono sub).trans_eq dim
    have zdim : finrank (Alg k) Z=2 := le_antisymm le (rk.trans size)
    have equals : Z=U := Submodule.eq_of_le_of_finrank_eq sub (zdim.trans dim.symm)
    obtain ⟨D,marked⟩ := quaternaryBaseFrame_marked M U dim fun x hx ↦ (base x).mpr hx
    have on (z : Vec K 2) : M.mapValue (D.source (0,z))=0 := (base _).mpr ((marked 0 z).mpr rfl)
    have read (z x y : Vec K 2) := D.jacobian_base_apply on z x y
    have image (z : Vec K 2) : (jacobian M.outputs (D.source (0,z))).mulVecLin.range=(D.transverse z).range := by
      ext w
      constructor
      · rintro ⟨a,rfl⟩; obtain ⟨⟨x,y⟩,rfl⟩ := D.source.surjective a; exact ⟨x,(read z x y).symm⟩
      · rintro ⟨x,rfl⟩; exact ⟨D.source (x,0),read z x 0⟩
    apply transversePencil_image_obstruction D J (le_antisymm (size.trans le) rk)
    · intro z x
      exact ranges _ (equals ▸ (marked 0 z).mpr rfl)
        (image z ▸ LinearMap.mem_range_self (D.transverse z) x)
    intro z nz
    have np : D.source (0,z)≠0 := fun zero ↦ nz (congrArg Prod.snd (D.source.map_eq_zero_iff.mp zero))
    have lo : 2≤(jacobian M.outputs (D.source (0,z))).rank := full _ np (on z)
    rw [←finrank_range_mulVecLin,image] at lo
    have total := (D.transverse z).finrank_range_add_finrank_ker
    rw [finrank_fin_fun] at total
    change finrank (Alg k) (D.transverse z).range+finrank (Alg k) (D.transverse z).ker=2 at total
    change 2≤finrank (Alg k) (D.transverse z).range at lo
    have dz : finrank (Alg k) (D.transverse z).ker=0 := by omega
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp dz)
  apply Submodule.eq_of_le_of_finrank_eq _ (geometricPlaneAction_finrank σ _)
  intro x hx
  have h : endpointNormalProjection E x∈Z := ⟨x,hx,rfl⟩
  exact (Submodule.mem_bot _).mp (trivial ▸ h)

/-- A genuinely moving conjugate in `Claim.singleLineSmallFibers` forces a rank-one base
direction. The general finite-fibre and small-fibre assumptions exclude
rank zero at every nonzero point of the base. -/
theorem singleLine_movingFreePlane_rankOne {k : Type} [Field k] {n f : ℕ}
    (E : Endpoint k n f 4) (li : LinearIndependent (Alg k) E.H) (two : (2:Alg k)≠0)
    (line : singleLine (endpointNormalForms E li).base) (gen : (endpointNormalForms E li).genericallyFinite)
    (small : ∀ y≠0,affineDim ((endpointNormalForms E li).fiber y)≤1) (σ : Alg k ≃ₐ[k] Alg k)
    (moving : geometricPlaneAction n σ (geometricEndpointFreePlane E)≠geometricEndpointFreePlane E) :
    ∃ p : Vec (Alg k) 4,p≠0 ∧ (endpointNormalForms E li).mapValue p=0 ∧ (jacobian E.H p).rank=1 := by
  let : NeZero (2:Alg k) := ⟨two⟩
  let M := endpointNormalForms E li
  obtain ⟨U,dim,fibre⟩ := normalForms_singleLine_zeroFiber M line
  have base (p) : M.mapValue p=0 ↔ p∈U := Set.ext_iff.mp fibre p
  obtain ⟨D,mark⟩ := quaternaryBaseFrame_marked M U dim fun p hp ↦ (base p).mpr hp
  obtain ⟨_,_,strata⟩ := D.baseJacobian_strata gen (fun x z ↦ (base _).trans (mark x z)) small
  by_contra! none
  apply moving (singleLine_unramified_freePlane_stable E li line two _ σ)
  intro p np on
  obtain ⟨⟨x,z⟩,rfl⟩ := D.source.surjective p
  obtain rfl : x=0 := (mark x z).mp ((base _).mp on)
  have nz : z≠0 := by rintro rfl; exact np D.source.map_zero
  have positive : 1≤(jacobian E.H (D.source (0,z))).rank := (strata z).2.1 nz
  exact lt_of_le_of_ne positive (Ne.symm (none _ np on))

/-- Actual residue-field normal coordinates for the `Claim.singleLineSmallFibers` subfamily with
no rank-one point on its geometric base line. -/
theorem singleLine_unramified_rationalFrame {k : Type} [Field k] [IsGalois k (Alg k)] {f : ℕ}
    {F : Poly k (f+4)} (hom : F.IsHomogeneous 3) (two : (2:Alg k)≠0)
    (model : geomNormal F 4 f (fun M ↦ singleLine M.base ∧ M.genericallyFinite ∧
      (∀ y≠0,affineDim (M.fiber y)≤1) ∧ ∀ p≠0,M.mapValue p=0 → 2≤(jacobian M.outputs p).rank)) :
    ∃ (e : Vec k (f+4) ≃ₗ[k] (Vec k f × Vec k 4)) (H : NormalForms k 4 f)
      (N : NormalForms (Alg k) 4 f),singleLine N.base ∧ N.genericallyFinite ∧
      (∀ y≠0,affineDim (N.fiber y)≤1) ∧ (∀ i,N.outputs i=geometric (H.outputs i)) ∧
      ∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual := by
  obtain ⟨M,⟨L,onto,values⟩,line,gen,small,rank⟩ := model
  let K := Alg k
  have dims : finrank K (Vec K (f+4))=finrank K (Vec K f × Vec K 4) := by simp [finrank_prod]
  let J := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr onto,onto⟩
  let E : Endpoint k (f+4) f 4 := ⟨F,Set.univ,Set.univ,J,M.outputs,M.quadratic,M.residual,M.cubic,
    fun _ ↦ Iff.rfl,fun _ _ ↦ Iff.rfl,values⟩
  have stable := singleLine_unramified_freePlane_stable E M.independent line two rank
  obtain ⟨e,H,N,S,D,read,defined,phase⟩ := stablePlane_rationalNormalFrame hom M J values
    (fun σ x hx ↦ show extendVec σ.toRingHom x∈geometricEndpointFreePlane E from
      stable σ ▸ (show extendVec σ.toRingHom x∈geometricPlaneAction (f+4) σ (geometricEndpointFreePlane E) from ⟨x,hx,rfl⟩))
  refine ⟨e,H,N,?_,M.genericallyFinite_changeOutputCoordinates N S D read gen,?_,defined,phase⟩
  · obtain ⟨U,dim,fibre⟩ := normalForms_singleLine_zeroFiber M line
    let W := U.comap S.toLinearMap
    have rk := (Submodule.equivMapOfInjective S.toLinearMap S.injective W).finrank_eq
    rw [Submodule.map_comap_eq_of_surjective S.surjective] at rk
    refine ⟨W,rk.trans dim,Set.ext fun y ↦ ?_⟩
    change N.mapValue y.rep=0 ↔ S y.rep∈U
    rw [read,D.map_eq_zero_iff]
    exact Set.ext_iff.mp fibre _
  · intro y ny
    have pull : N.fiber y=S.toLinearMap ⁻¹' M.fiber (D.symm y) := by
      ext x
      change N.mapValue x=y ↔ M.mapValue (S x)=D.symm y
      rw [read,D.eq_symm_apply]
    rw [pull,affineDim_surjection_preimage _ S.surjective,S.ker,finrank_bot,Nat.cast_zero,add_zero]
    exact small _ (fun hz ↦ ny (D.symm.map_eq_zero_iff.mp hz))

/-- The original nonopposite transform on this subfamily has all four
split rows over its actual finite field. Both endpoint masks use the same
open for all characters, displacements and frequencies. -/
theorem singleLine_unramified_nonoppositeRows (top : Claim.topDegreeTwists) (f : ℕ) (hf : 4≤f) :
    ∃ (C : ℝ) (b p : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k],p<ringChar k →
      ∀ F : Poly k (f+4),F.IsHomogeneous 3 →
      geomNormal F 4 f (fun M ↦ singleLine M.base ∧ M.genericallyFinite ∧
        (∀ y≠0,affineDim (M.fiber y)≤1) ∧ ∀ x≠0,M.mapValue x=0 → 2≤(jacobian M.outputs x).rank) →
      ∃ Z : Set (Vec (Alg k) (f+4)),complexity Z ((f+4)+(4+max f 2+1)) ∧ codimAtLeast Z 2 ∧
        ∀ ψ : AddChar k ℂ,ψ≠1 → rows (fun v ↦ scalarPiece ψ F {x | ¬geomGrid Z x}
          (fun _ _ a r ↦ a*r*(a+r)≠0) (front v) (back v)) (finiteSupportTable (singleLinePairRow f)) b C := by
  obtain ⟨C,b,p,pos,estimate⟩ := singleLine_splitNonoppositeRows top f hf
  refine ⟨C,b,max p 2,pos,?_⟩
  intro k _ _ char F hom shape
  have odd : (2:k)≠0 := Ring.two_ne_zero (by omega)
  have two : (2:Alg k)≠0 := by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr odd
  obtain ⟨e,H,N,line,gen,small,over,form⟩ := singleLine_unramified_rationalFrame hom two shape
  obtain ⟨Z,cx,cod,_,all⟩ := estimate k (by omega) F e H N line gen small over form
  exact ⟨Z,cx,cod,all⟩

end DimensionGrowth
