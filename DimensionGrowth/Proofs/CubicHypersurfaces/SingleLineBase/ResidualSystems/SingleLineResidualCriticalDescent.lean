/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineUnramifiedBaseDescent
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputQuadraticAxisDescent
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineSingleEndpoint
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois
import all DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldConeSingularLifts
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricSingular

/-! Normal projections of conjugate free planes and the singular directions
of the residual cubic in a single-line presentation. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n f t : ℕ}

/-- Conjugates of the free plane consist of singular vectors of the
original cubic in its ambient geometric coordinates. -/
theorem endpointConjugate_mem_singularCone (E : Endpoint k n f t)
    (li : LinearIndependent (Alg k) E.H) (σ : Alg k ≃ₐ[k] Alg k) (v : Vec (Alg k) n)
    (hv : v ∈ geometricPlaneAction n σ (geometricEndpointFreePlane E)) :
    v ∈ singularCone (geometric E.F) := by
  obtain ⟨z,hz,rfl⟩ := hv
  obtain ⟨zero,crit⟩ := (endpointNormalForms E li).singular_of_normalZero E.frame.toLinearMap E.eqn z hz
  refine ⟨(geometricAut_eval σ E.F z).trans ((congrArg σ zero).trans σ.map_zero),fun i ↦ ?_⟩
  have der : pderiv i (geometric E.F) = geometric (pderiv i E.F) := pderiv_map ..
  change eval (extendVec σ.toRingHom z) (pderiv i (geometric E.F)) = 0
  rw [der,geometricAut_eval,←der,crit,map_zero]

/-- The free coordinates of a conjugate vector solve the transpose Jacobian
equation at its normal projection. This statement uses the original cubic
and the actual conjugate, in any number of normal variables. -/
theorem endpointConjugate_singularProjection (E : Endpoint k n f t)
    (li : LinearIndependent (Alg k) E.H) (two : (2 : Alg k) ≠ 0)
    (σ : Alg k ≃ₐ[k] Alg k) (v : Vec (Alg k) n)
    (hv : v ∈ geometricPlaneAction n σ (geometricEndpointFreePlane E)) :
    let p := (E.frame v).2
    (endpointNormalForms E li).mapValue p = 0 ∧ eval p E.G = 0 ∧
      (jacobian E.H p)ᵀ *ᵥ (E.frame v).1 + gradientAt E.G p = 0 := by
  intro p
  let M := endpointNormalForms E li
  have base : M.mapValue p = 0 := funext (endpointConjugate_normalZero E two σ v hv)
  have sing := endpointConjugate_mem_singularCone E li σ v hv
  have eq := E.eqn v
  change eval v (geometric E.F) = (E.frame v).1 ⬝ᵥ M.mapValue p + eval p E.G at eq
  rw [sing.1,base,dotProduct_zero,zero_add] at eq
  refine ⟨base,eq.symm,?_⟩
  have grad : gradientAt (geometric E.F) v = 0 := funext sing.2
  have ortho (x : Vec (Alg k) t) : x ⬝ᵥ ((jacobian E.H p)ᵀ *ᵥ (E.frame v).1 + gradientAt E.G p) = 0 := by
    let w := E.frame.symm (0,x)
    have coord : (E.frame w).2 = x := congrArg Prod.snd (E.frame.apply_symm_apply _)
    have polar := normalModel_basePolar M E.frame.toLinearMap E.eqn v w base
    simp only [LinearEquiv.coe_toLinearMap,coord,eval_polar_eq_dot_gradient] at polar
    have row (j : Fin f) : dot x (gradientAt (M.outputs j) p) = (jacobian E.H p *ᵥ x) j := dotProduct_comm ..
    change w ⬝ᵥ gradientAt (geometric E.F) v =
      (∑ j, (E.frame v).1 j * dot x (gradientAt (M.outputs j) p)) + dot x (gradientAt E.G p) at polar
    rw [grad,dotProduct_zero] at polar
    simp only [row] at polar
    rw [dotProduct_add,dotProduct_transpose_mulVec]
    exact polar.symm
  funext i
  simpa using ortho (Pi.single i 1)

/-- A conjugate that moves contains a vector projecting to a rank-one
base direction, with residual value zero and a genuine singular lift.
The rank-one point and the singular lift use the same direction. -/
theorem singleLine_moving_rankOne_singularProjection (E : Endpoint k n f 4)
    (li : LinearIndependent (Alg k) E.H) (two : (2 : Alg k) ≠ 0)
    (line : singleLine (endpointNormalForms E li).base) (gen : (endpointNormalForms E li).genericallyFinite)
    (small : ∀ y ≠ 0, affineDim ((endpointNormalForms E li).fiber y) ≤ 1)
    (σ : Alg k ≃ₐ[k] Alg k)
    (moving : geometricPlaneAction n σ (geometricEndpointFreePlane E) ≠ geometricEndpointFreePlane E) :
    ∃ v ∈ geometricPlaneAction n σ (geometricEndpointFreePlane E), let p := (E.frame v).2
      p ≠ 0 ∧ (endpointNormalForms E li).mapValue p = 0 ∧ (jacobian E.H p).rank = 1 ∧
      eval p E.G = 0 ∧ (jacobian E.H p)ᵀ *ᵥ (E.frame v).1 + gradientAt E.G p = 0 := by
  let K := Alg k
  let : NeZero (2 : K) := ⟨two⟩
  let M := endpointNormalForms E li
  let V := geometricPlaneAction n σ (geometricEndpointFreePlane E)
  let Z := V.map (endpointNormalProjection E)
  obtain ⟨U,dim,fibre⟩ := normalForms_singleLine_zeroFiber M line
  have base (p) : M.mapValue p = 0 ↔ p ∈ U := Set.ext_iff.mp fibre p
  have sub : Z ≤ U := by
    rintro _ ⟨v,hv,rfl⟩
    exact (base _).mp (funext (endpointConjugate_normalZero E two σ v hv))
  suffices there : ∃ p ∈ Z, p ≠ 0 ∧ (jacobian E.H p).rank = 1 by
    obtain ⟨_,⟨v,hv,rfl⟩,np,rk⟩ := there
    obtain ⟨on,van,lift⟩ := endpointConjugate_singularProjection E li two σ v hv
    exact ⟨v,hv,np,on,rk,van,lift⟩
  by_cases full : Z = U
  · obtain ⟨p,np,on,rk⟩ := singleLine_movingFreePlane_rankOne E li two line gen small σ moving
    exact ⟨p,full ▸ (base p).mp on,np,rk⟩
  have dimZ := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne sub full)
  rw [dim] at dimZ
  have outside : ¬V ≤ geometricEndpointFreePlane E := fun h ↦
    moving (Submodule.eq_of_le_of_finrank_eq h (geometricPlaneAction_finrank σ _))
  obtain ⟨v,hv,np⟩ := not_le_iff_exists_mem_notMem.mp outside
  let p := endpointNormalProjection E v
  have hp : p ∈ Z := ⟨v,hv,rfl⟩
  have on := (base p).mpr (sub hp)
  obtain ⟨J,size,variation⟩ := endpointConjugate_variationRank E two σ
  have subJ : (jacobian E.H p).mulVecLin.range ≤ J := by
    rintro _ ⟨x,rfl⟩
    have diff := variation p hp x
    change M.mapValue (x+p)-M.mapValue x ∈ J at diff
    rwa [M.axis_value_add x p on,add_sub_cancel_left] at diff
  have upper := (finrank_range_mulVecLin (jacobian E.H p)).symm.le.trans ((Submodule.finrank_mono subJ).trans size)
  obtain ⟨D,mark⟩ := quaternaryBaseFrame_marked M U dim fun z hz ↦ (base z).mpr hz
  obtain ⟨_,_,strata⟩ := D.baseJacobian_strata gen (fun x z ↦ (base _).trans (mark x z)) small
  obtain ⟨⟨x,z⟩,coords⟩ := D.source.surjective p
  have ground : D.source (x,z) ∈ U := coords ▸ sub hp
  obtain rfl : x = 0 := (mark x z).mp ground
  have nz : z ≠ 0 := by rintro rfl; exact np (coords.symm.trans D.source.map_zero)
  have lo : 1 ≤ (jacobian E.H p).rank := coords ▸ (strata z).2.1 nz
  exact ⟨p,hp,np,le_antisymm (upper.trans (Nat.le_of_lt_succ dimZ)) lo⟩

/-- If none of the rank-one directions admits a singular lift over a
zero of the residual, all conjugates fix the original free plane. -/
theorem singleLine_noSingularRankOne_freePlane_stable (E : Endpoint k n f 4)
    (li : LinearIndependent (Alg k) E.H) (two : (2 : Alg k) ≠ 0)
    (line : singleLine (endpointNormalForms E li).base) (gen : (endpointNormalForms E li).genericallyFinite)
    (small : ∀ y ≠ 0, affineDim ((endpointNormalForms E li).fiber y) ≤ 1)
    (obstruction : ∀ p ≠ 0, (endpointNormalForms E li).mapValue p = 0 → (jacobian E.H p).rank = 1 →
      eval p E.G = 0 → ∀ a, (jacobian E.H p)ᵀ *ᵥ a + gradientAt E.G p ≠ 0)
    (σ : Alg k ≃ₐ[k] Alg k) :
    geometricPlaneAction n σ (geometricEndpointFreePlane E) = geometricEndpointFreePlane E := by
  by_contra moving
  obtain ⟨v,_,np,on,rk,van,lift⟩ := singleLine_moving_rankOne_singularProjection E li two line gen small σ moving
  exact obstruction _ np on rk van _ lift

/-- The residual has a simple zero at each of its geometric zeros on the
projective base line, expressed using directions tangent to that line. -/
@[expose] def NormalForms.simpleBaseResidual (M : NormalForms k 4 f) : Prop :=
  ∀ p ≠ 0, M.mapValue p = 0 → eval p M.residual = 0 →
    ∃ w, M.mapValue w = 0 ∧ w ⬝ᵥ gradientAt M.residual p ≠ 0

private theorem baseTangent [NeZero (2 : k)] [IsAlgClosed k] (M : NormalForms k 4 f)
    (line : singleLine M.base) {p w : Vec k 4} (hp : M.mapValue p = 0) (hw : M.mapValue w = 0) :
    jacobian M.outputs p *ᵥ w = 0 := by
  obtain ⟨U,_,fibre⟩ := normalForms_singleLine_zeroFiber M line
  have base (x) : M.mapValue x = 0 ↔ x ∈ U := Set.ext_iff.mp fibre x
  have h := (base (w+p)).mpr (U.add_mem ((base w).mp hw) ((base p).mp hp))
  rwa [M.axis_value_add w p hp,hw,zero_add] at h

/-- A nonzero normal projection is a multiple root of the binary residual.
In particular a squarefree residual on the line forces the free plane
to descend, without a rank or fibre-size hypothesis. -/
theorem singleLine_simpleBaseResidual_freePlane_stable [NeZero (2 : Alg k)]
    (E : Endpoint k n f 4) (li : LinearIndependent (Alg k) E.H)
    (line : singleLine (endpointNormalForms E li).base)
    (simple : (endpointNormalForms E li).simpleBaseResidual) (σ : Alg k ≃ₐ[k] Alg k) :
    geometricPlaneAction n σ (geometricEndpointFreePlane E) = geometricEndpointFreePlane E := by
  apply Submodule.eq_of_le_of_finrank_eq _ (geometricPlaneAction_finrank σ _)
  intro v hv
  by_contra np
  obtain ⟨on,van,lift⟩ := endpointConjugate_singularProjection E li (NeZero.ne _) σ v hv
  obtain ⟨w,hw,nw⟩ := simple _ np on van
  apply nw
  have h := congrArg (fun c : Vec (Alg k) 4 ↦ w ⬝ᵥ c) lift
  rw [dotProduct_add,dotProduct_transpose_mulVec,
    show jacobian E.H (E.frame v).2 *ᵥ w = 0 from baseTangent _ line on hw,
    dotProduct_zero,zero_add,dotProduct_zero] at h
  exact h

/-- The same base line, simple residual and small-fibre hypotheses hold
in an actual ground-field frame for the effective cubic. -/
theorem singleLine_simpleBaseResidual_rationalFrame [IsGalois k (Alg k)]
    [NeZero (2 : Alg k)] [NeZero (3 : Alg k)] {F : Poly k (f+4)} (hom : F.IsHomogeneous 3)
    (model : geomNormal F 4 f (fun M ↦ singleLine M.base ∧ M.genericallyFinite ∧
      (∀ y ≠ 0, affineDim (M.fiber y) ≤ 1) ∧ M.simpleBaseResidual)) :
    ∃ (e : Vec k (f+4) ≃ₗ[k] (Vec k f × Vec k 4)) (H : NormalForms k 4 f), let R := H.geometricModel
      singleLine R.base ∧ R.genericallyFinite ∧ (∀ y ≠ 0, affineDim (R.fiber y) ≤ 1) ∧
      R.simpleBaseResidual ∧ ∀ a x, eval (e.symm (a,x)) F = dot a (H.mapValue x) + eval x H.residual := by
  let K := Alg k
  obtain ⟨M,⟨L,onto,values⟩,line,gen,small,simple⟩ := model
  have dims : finrank K (Vec K (f+4)) = finrank K (Vec K f × Vec K 4) := by simp [finrank_prod]
  let J := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr onto,onto⟩
  let E : Endpoint k (f+4) f 4 := ⟨F,Set.univ,Set.univ,J,M.outputs,M.quadratic,M.residual,M.cubic,
    fun _ ↦ Iff.rfl,fun _ _ ↦ Iff.rfl,values⟩
  have stable := singleLine_simpleBaseResidual_freePlane_stable E M.independent line simple
  obtain ⟨e,H,N,S,D,read,defined,⟨B,shear⟩,form⟩ := stablePlane_rationalNormalFrameWithShear hom M J values
    (fun σ x hx ↦ show extendVec σ.toRingHom x ∈ geometricEndpointFreePlane E from
      stable σ ▸ (show extendVec σ.toRingHom x ∈ geometricPlaneAction (f+4) σ (geometricEndpointFreePlane E)
        from ⟨x,hx,rfl⟩))
  let R := H.geometricModel
  have coords (x) : R.mapValue x = D (M.mapValue (S x)) :=
    (funext fun i ↦ congrArg (eval x) (defined i).symm).trans (read x)
  obtain ⟨line',gen',small'⟩ := M.singleLineSmallFibre_changeCoordinates R S D coords line gen small
  refine ⟨e,H,line',gen',small',?_,form⟩
  intro p np on van
  have base : M.mapValue (S p) = 0 := D.map_eq_zero_iff.mp ((coords p).symm.trans on)
  change eval p (geometric H.residual) = 0 at van
  rw [shear,base,show dot (B p) 0 = 0 from dotProduct_zero _,zero_add] at van
  obtain ⟨w,hw,nw⟩ := simple _ (S.map_ne_zero_iff.mpr np) base van
  have inside : R.mapValue (S.symm w) = 0 := by rw [coords,S.apply_symm_apply,hw,map_zero]
  have pol := (quadraticAxis_shearPolar M R S D B coords shear p (S.symm w) on (baseTangent R line' on inside)).2
  rw [S.apply_symm_apply] at pol
  exact ⟨S.symm w,inside,fun h ↦ nw (pol.symm.trans h)⟩

/-- If the residual does not vanish on the whole base line, the normal
projection of the entire Galois hull has dimension at most one. -/
theorem singleLine_nonzeroResidual_hullProjection [NeZero (2 : Alg k)]
    (E : Endpoint k n f 4) (li : LinearIndependent (Alg k) E.H)
    (line : singleLine (endpointNormalForms E li).base)
    (nonzero : ∃ p, (endpointNormalForms E li).mapValue p = 0 ∧ eval p E.G ≠ 0) :
    finrank (Alg k) ((endpointGaloisHull E).map (endpointNormalProjection E)) ≤ 1 := by
  let M := endpointNormalForms E li
  let N := endpointNormalProjection E
  let Z := (endpointGaloisHull E).map N
  obtain ⟨U,dim,fibre⟩ := normalForms_singleLine_zeroFiber M line
  have base (x) : M.mapValue x = 0 ↔ x ∈ U := Set.ext_iff.mp fibre x
  have projects : endpointGaloisHull E ≤ U.comap N := by
    apply iSup_le
    intro σ v hv
    exact (base _).mp (funext (endpointConjugate_normalZero E (NeZero.ne _) σ v hv))
  have incl : Z ≤ U := Submodule.map_le_iff_le_comap.mpr projects
  obtain ⟨p,hp,nz⟩ := nonzero
  have outside : p ∉ Z := by
    rintro ⟨v,hv,rfl⟩
    apply nz
    have eq := E.eqn v
    change eval v (geometric E.F) = (E.frame v).1 ⬝ᵥ M.mapValue (N v) + eval (N v) E.G at eq
    rwa [singleLine_endpointGaloisHull_zero E (NeZero.ne _) li line v hv,hp,dotProduct_zero,zero_add,eq_comm] at eq
  have rank := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne incl (fun eq ↦ outside (eq ▸ (base p).mp hp)))
  rw [dim] at rank
  exact Nat.le_of_lt_succ rank

end DimensionGrowth
