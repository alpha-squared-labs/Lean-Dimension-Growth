/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilParallelRayRows
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalDeletedRows
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreRankTwo
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankOriginal
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightSingularRays
import all DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectionCentre

/-! A marked direction may still belong to the original endpoint open.
Away from parallel displacements both endpoints necessarily miss that
direction; its parallel contribution is recovered on its own support. -/
public noncomputable section
open Matrix Module MvPolynomial Finset Submodule
open scoped Classical
namespace DimensionGrowth
open MovingRadical MovingEightPair MaskedRay Pencil

private def directionCross {k : Type} [Field k] (q : Vec k 2) : Vec k 2 →ₗ[k] k :=
  dotProductEquiv k (Fin 2) ![-q 1,q 0]

private theorem directionCross_apply {k : Type} [Field k] (q p : Vec k 2) :
    directionCross q p=q 0*p 1-q 1*p 0 := by
  change ![-q 1,q 0] ⬝ᵥ p=_
  simp [dotProduct,Fin.sum_univ_two];ring

private def excludeDirection {k : Type} [Field k] (M : EndpointOpen k) (q : Vec k 2) : EndpointOpen k where
  test t := M.test t ∧ directionCross q t≠0
  zero := fun hit ↦ M.zero hit.1
  smul t a na := by rw [M.smul t na,map_smul,smul_eq_mul,mul_ne_zero_iff,and_iff_right na]

private theorem excludeDirection_divisor {k : Type} [Field k] {E : ℕ} (M : EndpointOpen k) (div : rayDivisor M E)
    (q : Vec k 2) (nq : q≠0) : rayDivisor (excludeDirection M q) (E+1) := by
  obtain ⟨D,hom,nz,cut⟩ := div
  let v : Vec k 2 := ![-q 1,q 0]
  have ne : v≠0 := by
    intro z
    have a := congrFun z 0
    have b := congrFun z 1
    apply nq
    funext i;fin_cases i <;> simp_all [v]
  refine ⟨D*linForm v,hom.mul (linForm_hom _),mul_ne_zero nz (linForm_nonzero ne),?_⟩
  intro x hit
  rw [map_mul,mul_ne_zero_iff] at hit
  refine ⟨cut x hit.1,?_⟩
  convert hit.2 using 2
  change v ⬝ᵥ x=eval x (linForm v)
  simp [linForm,dotProduct]

private theorem excludeDirection_ray {k : Type} [Field k] [Fintype k] {m : ℕ}
    (ψ : AddChar k ℂ) (F : Poly k (m+2)) (M : EndpointOpen k) (γ : Point k 2) (h w : Vec k (m+2))
    (apart : directionCross γ.rep (back (m:=m) (n:=2) h)≠0) :
    deletedOneRay ψ F M γ h w=deletedOneRay ψ F (excludeDirection M γ.rep) γ h w := by
  let f := directionCross γ.rep
  have on (t : Vec k 2) (yes : onRay γ t) : f t=0 := by
    obtain ⟨c,eq⟩ := mem_span_singleton.mp (γ.submodule_eq ▸ yes.2)
    rw [←eq,map_smul,show f γ.rep=0 by rw [show f=directionCross γ.rep from rfl,directionCross_apply];ring,smul_zero]
  unfold deletedOneRay scalarPiece phaseSum
  apply congrArg (_*·)
  apply sum_congr rfl;intro a _
  apply sum_congr rfl;intro b _
  apply sum_congr rfl;intro x _
  simp only [Set.mem_ofPred_eq]
  congr 1
  apply propext
  constructor
  · rintro ⟨⟨first,last⟩,nz,centre⟩
    let p := back (m:=m) (n:=2) h
    let t := back (m:=m) (n:=2) x
    let r := b/(a+b)
    have den := right_ne_zero_of_mul nz
    have ab := left_ne_zero_of_mul nz
    have nr : r≠0 := div_ne_zero (right_ne_zero_of_mul ab) den
    have one : 1-r≠0 := by
      have eq : 1-r=a/(a+b) := by dsimp [r];field_simp;ring
      exact eq ▸ div_ne_zero (left_ne_zero_of_mul ab) den
    have eq : f (t+r • p)=0 := on _ centre
    rw [map_add,map_smul,smul_eq_mul] at eq
    have no : f t≠0 := by intro z;rw [z,zero_add] at eq;exact mul_ne_zero nr apart eq
    have lastNo : f (t+p)≠0 := by
      intro z
      rw [map_add] at z
      exact mul_ne_zero one apart (by linear_combination z-eq)
    exact ⟨⟨⟨first,no⟩,⟨last,lastNo⟩⟩,nz,centre⟩
  · rintro ⟨⟨⟨first,_⟩,⟨last,_⟩⟩,nz,centre⟩
    exact ⟨⟨first,last⟩,nz,centre⟩

theorem pencil_keptDirection_rows (m E : ℕ) (wide : 7≤m) : ∃ A B : ℕ,
    ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],3≤Fintype.card k →
    ∀ (P : Pencil k m) (F : Poly k (m+2)),F.IsHomogeneous 3 → effective F=m+2 →
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    ∀ (M : EndpointOpen k),rayDivisor M E → ∀ (γ : Point k 2),3≤(P.matrix γ.rep).rank → (P.matrix γ.rep).rank<m →
    (radicalRestriction (P.matrix γ.rep) (fun i ↦ eval γ.rep (P.b i))≠0 ∨ 5≤(P.matrix γ.rep).rank ∨ γ∈deletedDirections M) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (n:=m+2) (fun z ↦ if front z=0 then 0 else
      deletedOneRay ψ F M γ (front z) (back z)) A B := by
  obtain ⟨b,C,ordinary⟩ := maskedDeletedOneRows m (E+1) wide
  obtain ⟨b',C',original⟩ := maskedDeletedOneRows m E wide
  obtain ⟨d,par⟩ := pencil_parallelRay_rows m wide
  refine ⟨max C' (C+11),max b' (b+d),?_⟩
  intro k _ _ _ _ card P F hom full model M div γ low upper high ψ nt
  have odd : ringChar k≠2 := fun eq ↦ NeZero.ne (2:k) (by simpa using (ringChar.spec k 2).2 (by rw [eq]))
  by_cases already : γ∈deletedDirections M
  · exact ((original k card P F hom full model M div ψ nt odd γ already low upper).enlarge (le_max_left ..)).monoConstant
      (by exact_mod_cast le_max_left C' (C+11))
  let V := excludeDirection M γ.rep
  have deleted : γ∈deletedDirections V := (mem_deletedDirections V γ).mpr (fun ⟨_,no⟩ ↦ no (by rw [directionCross_apply];ring))
  have first := ordinary k card P F hom full model V (excludeDirection_divisor M div _ γ.rep_ne_zero) ψ nt odd γ deleted low upper
  have second := par k P F hom model M γ low (by tauto) ψ nt
  have both := fitsFifth_add (Nat.cast_nonneg C) (by norm_num : (0:ℝ)≤11) first second
  apply ((both.enlarge (le_max_right ..)).monoConstant (by push_cast;exact le_max_right ..)).of_norm_le
  intro z
  let h := front (m:=m+2) (n:=m+2) z
  let w := back (m:=m+2) (n:=m+2) z
  by_cases zero : h=0
  · simp only [show front z=0 from zero,ite_true,norm_zero];exact norm_nonneg _
  have nz : front z≠0 := zero
  simp only [nz,ite_false]
  by_cases aligned : directionCross γ.rep (back (m:=m) (n:=2) h)=0
  · have eq : γ.rep 0*(back (m:=m) (n:=2) (front z)) 1-γ.rep 1*(back (m:=m) (n:=2) (front z)) 0=0 :=
      (directionCross_apply ..).symm.trans aligned
    rw [ite_eq_left eq,show deletedOneRay ψ F V γ (front z) (back z)=0 from deletedOneRay_parallel_zero ψ F V γ deleted h w eq,zero_add]
  · have neq : γ.rep 0*(back (m:=m) (n:=2) (front z)) 1-γ.rep 1*(back (m:=m) (n:=2) (front z)) 0≠0 :=
      (directionCross_apply γ.rep (back (m:=m) (n:=2) h)) ▸ aligned
    rw [ite_eq_right neq,add_zero,excludeDirection_ray ψ F M γ h w aligned]

end DimensionGrowth
