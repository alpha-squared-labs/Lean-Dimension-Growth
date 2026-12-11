/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalVeronesePlane
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilZeroCentrePrincipalCover
import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixPencilRadicalRanks
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! With one marked rank-two member the kernel of an independent member
has at most two more dimensions than the common radical. Vanishing of all
radical outputs at a nonzero displacement costs one of the three binary
quadratic coefficients. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth
open RegularRadical MovingEightPair MovingRadical

theorem pencil_independentMember_rankCost {k : Type} [Field k] {m : ℕ}
    (P : Pencil k m) (p : Vec k 2) (hp : p 0≠0) :
    m≤(P.matrix p).rank+P.M₁.rank+finrank k P.commonRadical := by
  let U := (P.matrix p).mulVecLin.ker
  let V := P.M₁.mulVecLin.ker
  have incl : U⊓V≤P.commonRadical := by
    intro x hx
    rw [Pencil.commonRadical,Submodule.mem_iInf]
    intro t
    obtain ⟨a,b,h⟩ := Pencil.parameterCoordinates p ![0,1] (by simpa using hp) t
    change (P.matrix t)*ᵥx=0
    rw [h,P.matrix_combination,add_mulVec,smul_mulVec,smul_mulVec,show P.matrix ![0,1]=P.M₁ by simp [Pencil.matrix],
      show P.matrix p*ᵥx=0 from hx.1,show P.M₁*ᵥx=0 from hx.2,smul_zero,smul_zero,zero_add]
  have d := U.finrank_sup_add_finrank_inf_eq V
  have upper : finrank k (U ⊔ V : Submodule k _) ≤ m := (U ⊔ V).finrank_le.trans_eq (finrank_fin_fun k)
  have low := Submodule.finrank_mono incl
  have u := (P.matrix p).mulVecLin.finrank_range_add_finrank_ker
  have v := P.M₁.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at u v
  change (P.matrix p).rank+finrank k U=m at u
  change P.M₁.rank+finrank k V=m at v
  exact (show m≤(P.matrix p).rank+P.M₁.rank+finrank k (U⊓V : Submodule k _) by omega).trans
    (Nat.add_le_add_left low _)

/-- If every radical output vanishes at an off-hyperplane parameter, the
common radical embeds in the two-dimensional subspace of binary quadratics
vanishing there. -/
theorem pencil_commonRadical_dim_atSilent {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
    {m : ℕ} (P : Pencil k m) {F : Poly k (m+2)} (hom : F.IsHomogeneous 3) (full : effective F=m+2)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (p : Vec k 2) (hp : p 0≠0) (silent : ∀ a∈P.commonRadical,eval p (radicalOutput P a)=0) :
    finrank k P.commonRadical≤2 := by
  let E := splitEndpointCoordinates k m 2
  have frame : P.hasModel F := ⟨E.toLinearMap,E.surjective,fun x ↦ by
    have h := model (E x).1 (E x).2
    change eval (E.symm (E x)) F=_ at h
    rwa [E.symm_apply_apply] at h⟩
  have independent := P.commonRadical_output_ne_zero_of_translations (fun v ↦ vertex_of_cubic_translations hom v) full frame
  let W := homogeneousSubmodule (Fin 2) k 2
  let L := (Fintype.linearCombination k (fun i : Fin m ↦ (⟨P.b i,P.bquad i⟩ : W))).comp P.commonRadical.subtype
  have read (a : P.commonRadical) : (L a : Poly k 2)=radicalOutput P a := by
    simp only [L,LinearMap.comp_apply,Submodule.subtype_apply,Fintype.linearCombination_apply,
      Submodule.coe_sum,Submodule.coe_smul_of_tower,radicalOutput]
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro a ha
    apply Subtype.ext
    by_contra ne
    exact independent a a.property ne ((read a).symm.trans (congrArg Subtype.val (LinearMap.mem_ker.mp ha)))
  let ev := ((aeval (R:=k) p).toLinearMap).comp W.subtype
  have nev : ev≠0 := by
    intro z
    let f : W := ⟨X 0^2,(isHomogeneous_X k (0 : Fin 2)).pow 2⟩
    have eq : eval p (X 0^2)=0 := congrArg (fun (g : W →ₗ[k] k) ↦ g f) z
    exact (pow_ne_zero 2 hp) (by simpa using eq)
  have ran : L.range≤ev.ker := by
    rintro _ ⟨a,rfl⟩
    change eval p (L a : Poly k 2)=0
    rw [read]
    exact silent a a.property
  have dimW : finrank k W=3 := by
    rw [show W=homogeneousSubmodule (Fin 2) k 2 from rfl,TauCeti.finrank_homogeneousSubmodule_eq_multichoose,
      Fintype.card_fin,Nat.multichoose_eq];decide
  have dim := Module.Dual.finrank_ker_add_one_of_ne_zero (f:=ev) nev
  rw [dimW] at dim
  exact (LinearMap.finrank_range_of_inj inj).symm.le.trans ((Submodule.finrank_mono ran).trans (by omega))

/-- The complete zero-centre piece for an effective rank-two pencil on
any given radial endpoint mask away from the marked hyperplane, starting
at nine tangent coordinates. -/
theorem pencilZeroCentre_rankTwo_wide (m : ℕ) (nine : 9≤m) : ∃ A B : ℕ,
    ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)], 3≤Fintype.card k →
    ∀ (P : Pencil k m) (F : Poly k (m+2)), F.IsHomogeneous 3 → effective F=m+2 →
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    P.M₁.rank≤2 → ∀ (M : Vec k 2 → Prop), (∀ (c : k),c≠0 → ∀ t,M (c • t) ↔ M t) →
    (∀ t,M t → t 0≠0) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (n:=m+2) (fun z ↦ zeroOn ψ F M (front z) (back z)) A B := by
  obtain ⟨A,B,tables⟩ := pencilZeroCentre_rankOrActive m (by omega)
  refine ⟨A,B,?_⟩
  intro k _ _ _ _ card P F hom full model two M radial off ψ nt
  apply tables k card P F hom model M radial _ ψ nt
  intro t ht
  by_contra! denied
  have low := pencil_commonRadical_dim_atSilent P hom full model t (off t ht) denied.2
  have cost := pencil_independentMember_rankCost P t (off t ht)
  omega

end DimensionGrowth
