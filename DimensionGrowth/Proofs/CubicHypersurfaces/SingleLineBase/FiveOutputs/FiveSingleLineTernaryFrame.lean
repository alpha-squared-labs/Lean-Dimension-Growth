/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineCommonVertex
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryBasePointCoordinates
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AffineConeCentre
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryEndpointModels
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricGeometry
import Mathlib.Algebra.MvPolynomial.Funext

/-! The five outputs on the ternary quotient of a single-line
system are the five products omitting the square of its base point. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

theorem fiveSingleLine_smallImage_ternaryFrame {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    (M : NormalForms k 4 5) (line : singleLine M.base) (small : ¬M.genericallyFinite) :
    ∃ (J : (Vec k 3 × k) ≃ₗ[k] Vec k 4) (T : Vec k 5 ≃ₗ[k] Vec k 5),
      ∀ u a,T (M.mapValue (J (u,a)))=ternarySquareCentreMap u := by
  obtain ⟨v,nv,vertex⟩ := singleLine_smallImage_commonVertex M (by decide) line small
  let V := k ∙ v
  obtain ⟨Y,comp⟩ := V.exists_isCompl
  let e := Y.prodEquivOfIsCompl V comp.symm
  have dy := e.finrank_eq
  rw [finrank_prod,finrank_fin_fun,show finrank k V=1 from finrank_span_singleton nv] at dy
  let b := (finBasisOfFinrankEq k Y (show finrank k Y=3 by omega)).equivFun.symm
  let axis := LinearEquiv.toSpanNonzeroSingleton k _ v nv
  let J := (b.prodCongr axis).trans e
  let L := Y.subtype.comp b.toLinearMap
  have val (u : Vec k 3) (a : k) : J (u,a)=L u+a • v := rfl
  let q (i : Fin 5) := linearPullback L (M.outputs i)
  have omits (u : Vec k 3) (a : k) (i : Fin 5) : eval (J (u,a)) (M.outputs i)=eval u (q i) :=
    (eval_add_vertex _ (vertex i) _ _).trans (eval_linearPullback L u _).symm
  have ind : LinearIndependent k q := by
    refine Fintype.linearIndependent_iff.mpr fun c zero i ↦ Fintype.linearIndependent_iff.mp M.independent c ?_ i
    apply MvPolynomial.funext
    intro t
    obtain ⟨⟨u,a⟩,rfl⟩ := J.surjective t
    rw [map_zero]
    simp only [smul_eq_C_mul,map_sum,map_mul,eval_C,omits]
    simpa only [smul_eq_C_mul,map_sum,map_mul,eval_C,map_zero] using congrArg (eval u) zero
  let Q : NormalForms k 3 5 := ⟨q,fun i ↦ homogeneous_linearPullback L (M.quadratic i),ind,0,isHomogeneous_zero ..⟩
  obtain ⟨U,dim,base⟩ := normalForms_singleLine_zeroFiber M line
  obtain ⟨t,tu,tv⟩ := Set.not_subset.mp (show ¬(U : Set (Vec k 4))⊆V from fun le ↦ by
    have bound := Submodule.finrank_mono (show U≤V from le)
    rw [dim,show finrank k V=1 from finrank_span_singleton nv] at bound
    omega)
  obtain ⟨⟨u,a⟩,rfl⟩ := J.surjective t
  have nu : u≠0 := fun eq ↦ tv (by rw [val,eq,map_zero,zero_add];exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have root : Q.mapValue u=0 := funext fun i ↦
    (omits u a i).symm.trans (congrFun (show M.mapValue (J (u,a))=0 from (Set.ext_iff.mp base _).mpr tu) i)
  let p := Projectivization.mk k u nu
  obtain ⟨d,hd⟩ := Projectivization.exists_smul_eq_mk_rep k u nu
  have pr : p∈Q.base := by
    change Q.mapValue p.rep=0
    rw [←show (d:k) • u=p.rep from hd,Q.quadraticValue_scale,root,smul_zero]
  obtain ⟨S,T,square⟩ := fiveTernary_basePoint_coordinates Q ⟨p,pr⟩
  refine ⟨(S.symm.prodCongr (LinearEquiv.refl k k)).trans J,T,fun u a ↦ ?_⟩
  change T (M.mapValue (J (S.symm u,a)))=_
  rw [show M.mapValue (J (S.symm u,a))=Q.mapValue (S.symm u) from funext (omits _ _),square,S.apply_symm_apply]

end DimensionGrowth
