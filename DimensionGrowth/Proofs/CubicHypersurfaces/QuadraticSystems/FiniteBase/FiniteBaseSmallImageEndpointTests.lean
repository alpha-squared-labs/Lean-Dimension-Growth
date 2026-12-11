/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseRadicalActivityTests
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.QuaternaryFiniteGeometricRows
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreJumpSpecialization
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Specialization.FiniteProjectiveBaseSpecialization
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricSpecialization
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.QuaternaryFiniteRamifiedSpecialization
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.General.QuadraticLevelDimension

/-! The complete nonopposite endpoint relation is one chart over the
original coefficient ring. Its dimension-three parameter locus and the
activity of the residual have simultaneous reduction tests. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k] {f : ℕ}

@[expose] def NormalForms.thinThreeEndpoints (M : NormalForms k 4 f) : Prop :=
  dimAtMost {z : Vec k (4+f) | 3≤affineDim (fullEndpointFiber M (front z) (back z))} 5

theorem thinThreeEndpoints_outputTests (f : ℕ) : NormalOutputTests 4 f (fun _ _ M ↦ M.thinThreeEndpoints) := by
  intro R _ Q
  let A := Poly R (4+f)
  let x : Fin 4 → Poly A 6 := fun i ↦ X (i.castAdd 2)
  let p : Fin 4 → Poly A 6 := fun i ↦ C (X (i.castAdd f))
  let v : Fin f → Poly A 6 := fun i ↦ C (X (i.natAdd 4))
  let b : Poly A 6 := X ((0 : Fin 2).natAdd 4)
  let r : Poly A 6 := X ((1 : Fin 2).natAdd 4)
  let α : R →+* Poly A 6 := C.comp C
  let E (j : Fin f) := b*eval₂ α x (Q j)+r*eval₂ α (x+p) (Q j)+v j
  let openSet := b*r*(b+r)
  obtain ⟨S,keep⟩ := fibreJump_reductionTests openSet E 5
  refine ⟨S,?_⟩
  rintro K L _ _ _ _ φ ψ same M N old new thin
  have eq {B : Type} [Field B] (ρ : R →+* B) (W : NormalForms B 4 f)
      (maps : ∀ j,map ρ (Q j)=W.outputs j) (z : Vec B (4+f)) :
      chartFibreAt ρ z openSet E=fullEndpointFiber W (front z) (back z) := by
    ext y
    let ev := eval₂Hom (eval₂Hom ρ z) y
    have comp : ev.comp α=ρ := RingHom.ext (fun a ↦ by change eval₂ _ y (C (C a))=_;rw [eval₂_C,coe_eval₂Hom,eval₂_C])
    have val (Y : Fin 4 → Poly A 6) (w : Vec B 4) (h : ∀ i,ev (Y i)=w i) (i : Fin f) :
        ev (eval₂ α Y (Q i))=W.mapValue w i := by
      change ev (eval₂Hom α Y (Q i))=_
      rw [MvPolynomial.map_eval₂Hom,comp,show (fun i ↦ ev (Y i))=w from funext h]
      exact (eval_map ..).symm.trans (congrArg (eval w) (maps i))
    have bx : ev b=back (m:=4) (n:=2) y 0 := eval₂_X ..
    have rx : ev r=back (m:=4) (n:=2) y 1 := eval₂_X ..
    have vx (i : Fin f) : ev (v i)=back (m:=4) z i := by
      change eval₂ _ y (C _) = _
      rw [eval₂_C,coe_eval₂Hom,eval₂_X];rfl
    have xx (i) : ev (x i)=front (m:=4) (n:=2) y i := eval₂_X ..
    have pp (i) : ev (p i)=front (n:=f) z i := by
      change eval₂ _ y (C _) = _
      rw [eval₂_C,coe_eval₂Hom,eval₂_X];rfl
    have plus (i) : ev ((x+p) i)=(front (m:=4) (n:=2) y+front (n:=f) z) i := by
      rw [Pi.add_apply,map_add,xx,pp,Pi.add_apply]
    change ((∀ j,ev (E j)=0) ∧ ev openSet≠0) ↔ (_≠0 ∧ _= -_)
    simp only [E,openSet,map_add,map_mul,bx,rx,vx,val x _ xx,val (x+p) _ plus,_root_.funext_iff,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.neg_apply,add_eq_zero_iff_eq_neg]
    tauto
  have result := keep K L φ ψ same (fun r ↦ 3≤r) (by
    simpa only [eq φ M old,Nat.cast_ofNat] using (show dimAtMost {z : Vec K (4+f) | 3≤affineDim (fullEndpointFiber M (front z) (back z))} 5 from thin))
  simpa only [eq ψ N new,Nat.cast_ofNat,NormalForms.thinThreeEndpoints] using result

@[expose] def NormalForms.activeThinEndpoints (M : NormalForms k 4 f) : Prop :=
  M.base.Finite ∧ M.thinThreeEndpoints ∧ M.activeOnNormalRadical

theorem activeThinEndpoints_systemTests (f : ℕ) :
    NormalSystemTests 4 f (fun _ _ M ↦ M.activeThinEndpoints) := by
  intro R _ Q G
  obtain ⟨T,finite⟩ := finiteProjectiveBase_reductionTests Q
  obtain ⟨U,thin⟩ := thinThreeEndpoints_outputTests f R Q
  obtain ⟨V,active⟩ := activeNormalRadical_systemTests f R Q G
  refine ⟨(T∪U)∪V,?_⟩
  rintro K L _ _ _ _ φ ψ same M N old new oldG newG ⟨fin,dim,act⟩
  exact ⟨finite K L φ ψ (fun a ha ↦ same a (by simp [ha])) M N (fun i ↦ (old i).symm) (fun i ↦ (new i).symm) fin,
    thin K L φ ψ (fun a ha ↦ same a (by simp [ha])) M N old new dim,
    active K L φ ψ (fun a ha ↦ same a (by simp [ha])) M N old new oldG newG act⟩

end DimensionGrowth
