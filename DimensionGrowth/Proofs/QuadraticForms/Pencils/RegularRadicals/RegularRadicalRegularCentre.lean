/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalCentreFibres
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilRegularCentre
import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightGroundPencil
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilCommonRadicalOutput
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalEndpointOpen
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayRankRows

/-! Integration at the regular centres of the count for pencils regular modulo the common radical.
Orthogonality on the actual common radical restricts the two normal coordinates to a binary
quadratic level set before the scalar pair is normalized. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
open DimensionGrowth.Pencil
open DimensionGrowth.MovingEightPair
namespace DimensionGrowth.RegularRadical
variable {k : Type} [Field k] [Fintype k] {N m : ℕ}

@[expose] def regularPart (ψ : AddChar k ℂ) (F : Poly k (N+2)) (P : Pencil k N)
    (h w : Vec k (N+2)) : ℂ :=
  scalarPiece ψ F P.regularRadicalMask (fun h x a r ↦
    a*r*(a+r)≠0 ∧ regularDirection P (back (m:=N) (x+(r/(a+r)) • h))) h w

private theorem tangentPlane_bound (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (P : Pencil k N) {F : Poly k (N+2)}
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (width : m+finrank k P.commonRadical=N) {σ : k} (nz : σ≠0)
    (v : Vec k N) (l : Vec k 2) (first second : Vec k 2 → Prop) :
    ‖∑ t : Vec k 2,if regularDirection P t ∧ first t ∧ second t then rayTangentSum ψ F t σ 1 v l else 0‖ ≤
      ((compatibleCentres P σ v).card:ℝ)*residueSize k^((N:ℝ)-m/2) := by
  let weight (t : Vec k 2) := if regularDirection P t ∧ first t ∧ second t then rayTangentSum ψ F t σ 1 v l else 0
  let T := compatibleCentres P σ v
  have off (t : Vec k 2) (ht : t∉T) : weight t=0 := by
    by_cases on : regularDirection P t ∧ first t ∧ second t
    swap
    · exact ite_eq_right on
    simp only [weight,ite_eq_left on]
    have bad : ¬∀ a∈P.commonRadical,σ*eval t (radicalOutput P a)+dot v a=0 :=
      fun ok ↦ ht (mem_filter.mpr ⟨mem_univ _,on.1,ok⟩)
    push Not at bad
    obtain ⟨a,ha,live⟩ := bad
    have ka : a∈(P.matrix t).mulVecLin.ker := on.1.1.symm ▸ ha
    apply rayTangent_offRadical ψ nt odd P model t σ 1 v l
    refine ⟨a,ka,?_⟩
    change (((σ*1^2) • (fun i ↦ eval t (P.b i))+v) ⬝ᵥ a)≠0
    rw [one_pow,mul_one,add_dotProduct,smul_dotProduct,smul_eq_mul]
    rwa [output_eval] at live
  change ‖∑ t,weight t‖≤_
  rw [←sum_subset (subset_univ T) (fun t _ h ↦ off t h)]
  apply (norm_sum_le ..).trans
  have per (t) (_ : t∈T) : ‖weight t‖≤residueSize k^((N:ℝ)-m/2) := by
    by_cases on : regularDirection P t ∧ first t ∧ second t
    · have rank := (P.matrix t).mulVecLin.finrank_range_add_finrank_ker
      rw [finrank_range_mulVecLin,on.1.1,finrank_fin_fun] at rank
      have count := Nat.add_right_cancel (rank.trans width.symm)
      simpa only [weight,ite_eq_left on,count] using
        rayTangent_norm_le ψ nt odd P model t (by simpa using nz : σ*1≠0) v l
    · simpa only [weight,ite_eq_right on,norm_zero] using
        Real.rpow_nonneg (show 0≤residueSize k from Nat.cast_nonneg _) ((N:ℝ)-m/2)
  exact (sum_le_sum per).trans_eq (by simp [T,nsmul_eq_mul])

private theorem normalized_bound [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ) (nt : ψ≠1)
    (odd : ringChar k≠2) {F : Poly k (N+2)} (hom : F.IsHomogeneous 3) (P : Pencil k N)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (width : m+finrank k P.commonRadical=N) (D : ℝ) (nonneg : 0≤D)
    (cap : ∀ σ : k,σ≠0 → ∀ v : Vec k N,((compatibleCentres P σ v).card:ℝ)≤D)
    (h w : Vec k (N+2)) : ‖regularPart ψ F P h w‖≤D*residueSize k^((N:ℝ)-m/2) := by
  let Q := residueSize k
  let bound := D*Q^((N:ℝ)-m/2)
  have pos : 0<Q := Nat.cast_pos.mpr Fintype.card_pos
  let S := P.regularRadicalMask
  let slice (a b : k) := phaseSum ψ {x | appendMask S h x ∧ a*b*(a+b)≠0 ∧
    regularDirection P (back (m:=N) (x+(b/(a+b)) • h))} (fun x ↦ a*eval x F+b*eval (x+h) F+dot w x)
  have each (a b : k) : ‖slice a b‖≤bound := by
    by_cases live : a*b*(a+b)≠0
    swap
    · simpa only [slice,phaseSum,Set.mem_ofPred_eq,live,false_and,and_false,ite_false,sum_const_zero,norm_zero] using
        mul_nonneg nonneg (Real.rpow_nonneg pos.le ((N:ℝ)-m/2))
    have den := (mul_ne_zero_iff.mp live).2
    dsimp only [slice,S]
    rw [Set.ext (a:={x | appendMask P.regularRadicalMask h x ∧ a*b*(a+b)≠0 ∧
          regularDirection P (back (m:=N) (x+(b/(a+b)) • h))})
        (b:={x | appendMask P.regularRadicalMask h x ∧ regularDirection P (back (m:=N) (x+(b/(a+b)) • h))})
        (fun _ ↦ ⟨fun ⟨s,_,t⟩ ↦ ⟨s,t⟩,fun ⟨s,t⟩ ↦ ⟨s,live,t⟩⟩),←regularDirection_mask P,
      normalCentre_fixedPair ψ hom (regularDirection P) (regularDirection P) h w a b den,
      norm_mul,AddChar.norm_apply,one_mul]
    exact (tangentPlane_bound ψ nt odd P model width den _ _ _ _).trans
      (mul_le_mul_of_nonneg_right (cap _ den _) (Real.rpow_nonneg pos.le _))
  change ‖(Fintype.card k:ℂ)⁻¹^2 * ∑ a : k,∑ b : k,slice a b‖≤bound
  rw [norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans
    (sum_le_sum fun a _ ↦ (norm_sum_le ..).trans (sum_le_sum fun b _ ↦ each a b))) (sq_nonneg _)).trans_eq
  simp only [sum_const,card_univ,nsmul_eq_mul]
  change Q⁻¹^2*(Q*(Q*bound))=bound
  field_simp

/-- The two regular-centre estimates, before stratifying the exceptional
six-dimensional quadratic block and the full Veronese surface. -/
theorem regularPart_bounds [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ) (nt : ψ≠1)
    (odd : ringChar k≠2) {F : Poly k (N+2)} (hom : F.IsHomogeneous 3) (full : effective F=N+2)
    (P : Pencil k N)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (width : m+finrank k P.commonRadical=N) (h w : Vec k (N+2)) :
    ‖regularPart ψ F P h w‖≤2*residueSize k^((N:ℝ)-m/2+1) ∧
    (2≤finrank k P.commonRadical → ‖regularPart ψ F P h w‖≤4*residueSize k^((N:ℝ)-m/2)) := by
  have pos : 0<residueSize k := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · have bd := normalized_bound ψ nt odd hom P model width (2*residueSize k) (by linarith)
      (fun σ nz v ↦ by change _≤2*(Fintype.card k:ℝ); exact_mod_cast compatibleCentres_card_le P nz v) h w
    rw [Real.rpow_add_one pos.ne']
    linarith only [bd,show (2*residueSize k)*residueSize k^((N:ℝ)-m/2)=2*(residueSize k^((N:ℝ)-m/2)*residueSize k) by ring]
  intro two
  let E := splitEndpointCoordinates k N 2
  have frame : P.hasModel F := ⟨E.toLinearMap,E.surjective,fun x ↦ by
    have h := model (E x).1 (E x).2
    change eval (E.symm (E x)) F=_ at h
    rwa [E.symm_apply_apply] at h⟩
  have ind := P.commonRadical_output_ne_zero_of_translations (fun v ↦ vertex_of_cubic_translations hom v) full frame
  exact normalized_bound ψ nt odd hom P model width 4 (by norm_num)
    (fun σ nz v ↦ by exact_mod_cast compatibleCentres_card_four P two ind nz v) h w

/-- A codimension-zero row suffices outside the two critical widths
(rational radical dimension one, rank six) and (dimension three, rank four). -/
theorem regularPart_fitsFifth [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ) (nt : ψ≠1)
    (odd : ringChar k≠2) {F : Poly k (N+2)} (hom : F.IsHomogeneous 3) (full : effective F=N+2)
    (P : Pencil k N)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (width : m+finrank k P.commonRadical=N) (seven : 7≤N) (four : 4≤m) (active : m<N) (small : N≤m+3)
    (ordinary : (m,N)≠(6,7) ∧ (m,N)≠(4,7)) :
    fitsFifth (fun z : Vec k ((N+2)+(N+2)) ↦ if front z=0 then 0 else
      regularPart ψ F P (front z) (back z)) 4 ((N+2)+(N+2)) := by
  let G := fun z : Vec k ((N+2)+(N+2)) ↦ if front z=0 then 0 else regularPart ψ F P (front z) (back z)
  have units : (m≠6 ∨ N≠7) ∧ (m≠4 ∨ N≠7) := by simpa only [ne_eq,Prod.mk.injEq,not_and_or] using ordinary
  have pos : 0≤residueSize k := Nat.cast_nonneg _
  by_cases two : 2≤finrank k P.commonRadical
  · have diff : N+6≤3*m := by omega
    have bd : (N:ℝ)+6≤3*m := by exact_mod_cast diff
    apply wholeRow seven G ((N:ℝ)-m/2) 4 (by linarith)
    intro z
    dsimp only [G]
    split_ifs
    · simpa only [norm_zero] using mul_nonneg (by norm_num : 0≤(4:ℝ)) (Real.rpow_nonneg pos _)
    · exact (regularPart_bounds ψ nt odd hom full P model width _ _).2 two
  have diff : N+12≤3*m := by omega
  have bd : (N:ℝ)+12≤3*m := by exact_mod_cast diff
  apply wholeRow seven G ((N:ℝ)-m/2+1) 4 (by linarith)
  intro z
  dsimp only [G]
  split_ifs
  · simpa only [norm_zero] using mul_nonneg (by norm_num : 0≤(4:ℝ)) (Real.rpow_nonneg pos _)
  · exact (regularPart_bounds ψ nt odd hom full P model width _ _).1.trans
      (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg pos _))

end DimensionGrowth.RegularRadical
