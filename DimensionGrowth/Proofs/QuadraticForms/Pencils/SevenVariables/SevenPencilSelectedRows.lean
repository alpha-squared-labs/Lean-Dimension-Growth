/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SevenVariables.SevenPencilSelectedAxis
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SevenVariables.SevenPencilRegularCentreDivisor
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SevenVariables.SevenPencilPositiveOffAxis
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SevenVariables.SevenPencilPositiveGenericPair
import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalPhysicalRows
import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightGroundPencil
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilCommonRadicalOutput

/-! The seven-variable positive-radical pencil on the common endpoint
open deleting the marked axis and the nonregular ground directions. -/
public noncomputable section
open Module MvPolynomial Matrix Finset
open scoped Classical
namespace DimensionGrowth.Pencil
open MovingEightPair MovingRadical RegularRadical MaskedRay

theorem sevenPositive_selectedRows (projection : Claim.projectScalarStrata) : ∃ (K : ℝ) (B p : ℕ),0≤K ∧
    ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],p<ringChar k → 7≤Fintype.card k →
    ∀ (P : Pencil k 7) (F : Poly k 9),F.IsHomogeneous 3 → effective F=9 →
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    P.M₁.rank=2 → (∀ v,quad P.M₁ v=0 → P.M₁ *ᵥ v=0) → radicalRestriction P.M₁ (fun i ↦ eval ![0,1] (P.b i))≠0 →
    0<finrank k P.commonRadical → (∀ t : Vec k 2,t 0≠0 → 3≤(P.matrix t).rank) →
    ∃ (d : ℕ) (D : Poly k 2),0<d ∧ d≤9 ∧ D.IsHomogeneous d ∧ D≠0 ∧ eval ![0,1] D=0 ∧
      ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (n:=9) (fun z ↦ if front z=0 then 0 else
        scalarPiece ψ F {x | eval (back (m:=7) x) D≠0} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) K B := by
  obtain ⟨b,A,p,project⟩ := selectedPhysicalRowsOn projection 7 12 10 (by decide) (by decide) 4 (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨C,j,nn,ray⟩ := sevenPositive_offAxisTablesOfRays 9 A b (Nat.cast_nonneg _)
  obtain ⟨a,c,axis⟩ := sevenSelected_axisRows
  refine ⟨a+C,c+j,p,add_nonneg (Nat.cast_nonneg _) nn,?_⟩
  intro k _ _ _ _ char card P F hom full model two anis twist pos low
  obtain ⟨s,_,_,width,_⟩ := pencil_anisotropicAxis_peak P card
    ⟨![1,0],by have h := low ![1,0] (by simp);omega⟩ anis
  let e := splitEndpointCoordinates k 7 2
  have frame : P.hasModel F := ⟨e.toLinearMap,e.surjective,fun x ↦ by
    have eq := model (e x).1 (e x).2
    change eval (e.symm (e x)) F=_ at eq
    rwa [e.symm_apply_apply] at eq⟩
  have ind := P.commonRadical_output_ne_zero_of_translations (fun v ↦ vertex_of_cubic_translations hom v) full frame
  obtain ⟨u,hu,nu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp pos)
  obtain ⟨d,D,dp,dc,dh,nz,cut⟩ := offAxis_regularCentreDivisor P width ⟨s,rfl⟩ ⟨u,hu,ind u hu nu⟩
  have cap : d≤9 := by omega
  let M := EndpointOpen.ofForm D dh dp
  have test (t : Vec k 2) : M.test t ↔ t 0≠0 ∧ regularDirection P t := cut t
  have div : rayDivisor M 9 := by
    refine ⟨D*X 0^(9-d),?_,mul_ne_zero nz (pow_ne_zero _ (X_ne_zero _)),fun v hv ↦ ?_⟩
    · simpa only [show d+1*(9-d)=9 by omega] using dh.mul ((isHomogeneous_X k (0:Fin 2)).pow (9-d))
    · exact left_ne_zero_of_mul (show eval v D * eval v (X 0^(9-d))≠0 by rwa [←map_mul])
  let O := {t | eval t (geometric D)≠0}
  obtain ⟨H,cx,V,mem,count,planes,defn,stable⟩ := polynomialOpen dp D dh nz
  have adm : admissibleOpen H O 12 := ⟨cx.enlarge (by omega),V,mem,by omega,planes,defn,stable⟩
  have grid (t : Vec k 2) : geomGrid O t ↔ M.test t := by
    change eval ((algebraMap k (Alg k)) ∘ t) (MvPolynomial.map _ D)≠0 ↔ eval t D≠0
    rw [←MvPolynomial.map_eval,map_ne_zero_iff _ (algebraMap k (Alg k)).injective]
  refine ⟨d,D,dp,cap,dh,nz,by by_contra bad;exact ((cut ![0,1]).mp bad).1 rfl,?_⟩
  intro ψ nt
  let U (z : Vec k (9+9)) := genericPairTerm ψ F M.test M.test (front z) (back z)
  have projected := project k char F hom M M H H O O adm adm grid grid ψ nt U (fun _ _ _ ↦ rfl)
    (fun z v ↦ by
      change ‖genericPairTerm ψ F M.test M.test (front z) (back z) v‖≤4*residueSize k^((10:ℝ)/2)
      simpa only [show (10:ℝ)/2=5 by norm_num] using
      sevenPositive_genericPair P width pos ind F hom model M.test M.test (fun t ht ↦ ((test t).mp ht).2) ψ nt (front z) (back z) v)
  have generic : fitsFifth (n:=9) (fun z ↦ if front z=0 then 0 else
      genericPart ψ F M.test (fun t ↦ t 0≠0 ∧ regularDirection P t) (front z) (back z)) A b := by
    have equal : (fun t : Vec k 2 ↦ t 0≠0 ∧ regularDirection P t)=M.test := funext fun t ↦ propext (test t).symm
    simpa only [equal,genericPart_eq_average,U] using projected
  have off := ray k card P F hom full model two anis pos low M div (fun γ inS ↦ Or.inr
    ((MaskedRay.mem_deletedDirections M γ).mpr fun good ↦ (RegularRadical.mem_deletedDirections P γ).mp
      (mem_filter.mp inS).1 ((test γ.rep).mp good).2)) ψ nt generic
  exact sevenSelected_joinOffAxis F M ψ (Nat.cast_nonneg a) nn
    (axis k (by omega) P F hom full model two twist M (fun t ↦ (test t).mp) ψ nt) off

end DimensionGrowth.Pencil
