/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalRemainingCentres
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalEndpointOpen
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightSingularRays
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum

/-! Distinct rational punctured rays for the count for pencils regular modulo the common radical deletion.
A single maximal minor times one active radical output bounds their number. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
open DimensionGrowth.MovingEightPair
namespace DimensionGrowth.RegularRadical
variable {k : Type} [Field k] [Fintype k] {N m : ℕ}

@[expose] def deletedDirections (P : Pencil k N) : Finset (Point k 2) :=
  {γ : Point k 2 | ¬regularDirection P γ.rep}.toFinite.toFinset

theorem mem_deletedDirections (P : Pencil k N) (γ : Point k 2) :
    γ∈deletedDirections P ↔ ¬regularDirection P γ.rep := Set.Finite.mem_toFinset _

omit [Fintype k] in
theorem regularDirection_smul (P : Pencil k N) (t : Vec k 2) {a : k} (nz : a≠0) :
    regularDirection P (a • t) ↔ regularDirection P t := by
  unfold regularDirection
  rw [←rank_iff_kernel P (stacked_rank_add_radical P),←rank_iff_kernel P (stacked_rank_add_radical P),
    Pencil.matrix_smul,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero nz)]
  apply and_congr_right; intro _
  apply exists_congr;intro b
  apply and_congr_right;intro _
  rw [(output_hom P b).eval_smul,mul_ne_zero_iff,and_iff_right (pow_ne_zero _ nz)]

omit [Fintype k] in
theorem regularDirection_zero (P : Pencil k N) : ¬regularDirection P 0 := by
  rintro ⟨_,a,_,live⟩
  exact live (by simpa using (output_hom P a).eval_smul (0:k) (0:Vec k 2))

theorem deletedDirections_card (P : Pencil k N) (width : m+finrank k P.commonRadical=N)
    (peak : ∃ t : Vec k 2,(P.matrix t).rank=m) (active : ∃ a∈P.commonRadical,radicalOutput P a≠0) :
    (deletedDirections P).card≤m+2 := by
  obtain ⟨p,rk⟩ := peak
  obtain ⟨D,homD,nzD,cut⟩ := regularDirectionMinor P p rk width
  obtain ⟨a,ha,nz⟩ := active
  let G := D*radicalOutput P a
  let T := (hypersurface G).toFinite.toFinset
  obtain ⟨_,cap⟩ := zeroDimensional_pointCount _ (hypersurface_dimDegree (d:=0)
    (homD.mul (output_hom P a)) (mul_ne_zero nzD nz) (by omega))
  rw [idealPoints_span_form] at cap
  apply (Finset.card_le_card (t:=T) ?_).trans
    (by simpa only [T,G,←Set.ncard_eq_toFinset_card] using cap)
  intro γ mem
  have bad := (mem_deletedDirections P γ).mp mem
  apply ((hypersurface G).toFinite.mem_toFinset).mpr
  change eval γ.rep G=0
  rw [show G=D*radicalOutput P a from rfl,map_mul,mul_eq_zero]
  by_contra! both
  exact bad ⟨cut _ both.1,a,ha,both.2⟩

@[expose] def deletedOneRay (ψ : AddChar k ℂ) (F : Poly k (N+2)) (P : Pencil k N)
    (γ : Point k 2) (h w : Vec k (N+2)) : ℂ :=
  scalarPiece ψ F P.regularRadicalMask (fun h x a b ↦ a*b*(a+b)≠0 ∧
    onRay γ (back (m:=N) (n:=2) (x+(b/(a+b)) • h))) h w

private theorem indicator (P : Pencil k N) (t : Vec k 2) (v : ℂ) :
    (if t≠0 ∧ ¬regularDirection P t then v else 0)=∑ γ∈deletedDirections P,if onRay γ t then v else 0 := by
  by_cases nt : t=0
  · simp [nt,onRay]
  let q := Projectivization.mk k t nt
  have test : q∈deletedDirections P ↔ ¬regularDirection P t := by
    obtain ⟨a,rep⟩ := Projectivization.exists_smul_eq_mk_rep k t nt
    change (a:k) • t=q.rep at rep
    rw [mem_deletedDirections,←rep,regularDirection_smul P t a.ne_zero]
  simp only [onRay_iff nt,and_iff_right nt]
  change (if ¬regularDirection P t then v else 0)=∑ γ∈deletedDirections P,if γ=q then v else 0
  rw [sum_ite_eq'];by_cases vq : q∈deletedDirections P
  · rw [ite_eq_left vq,ite_eq_left (test.mp vq)]
  · rw [ite_eq_right vq,ite_eq_right (mt test.mpr vq)]

theorem deletedPart_eq_raySum (ψ : AddChar k ℂ) (F : Poly k (N+2)) (P : Pencil k N) (h w : Vec k (N+2)) :
    deletedPart ψ F P h w=∑ γ ∈ deletedDirections P,deletedOneRay ψ F P γ h w := by
  unfold deletedPart deletedOneRay scalarPiece phaseSum
  rw [←mul_sum]
  apply congrArg (_*·)
  rw [sum_comm (s:=deletedDirections P)]
  apply sum_congr rfl;intro a _
  rw [sum_comm (s:=deletedDirections P)]
  apply sum_congr rfl;intro b _
  rw [sum_comm (s:=deletedDirections P)]
  apply sum_congr rfl;intro x _
  let t := back (m:=N) (n:=2) (x+(b/(a+b)) • h)
  let v := ψ (a*eval x F+b*eval (x+h) F+dot w x)
  simp only [Set.mem_ofPred_eq]
  change (if appendMask P.regularRadicalMask h x ∧ a*b*(a+b)≠0 ∧ t≠0 ∧ ¬regularDirection P t then v else 0)=
    ∑ γ∈deletedDirections P,if appendMask P.regularRadicalMask h x ∧ a*b*(a+b)≠0 ∧ onRay γ t then v else 0
  by_cases mask : appendMask P.regularRadicalMask h x
  · by_cases live : a*b*(a+b)≠0
    · simpa only [and_iff_right mask,and_iff_right live] using indicator P t v
    · simp [live]
  · simp [mask]

theorem deletedOneRay_parallel_zero (ψ : AddChar k ℂ) (F : Poly k (N+2)) (P : Pencil k N)
    (γ : Point k 2) (bad : γ∈deletedDirections P) (h w : Vec k (N+2))
    (par : γ.rep 0*(back (m:=N) (n:=2) h) 1-γ.rep 1*(back (m:=N) (n:=2) h) 0=0) :
    deletedOneRay ψ F P γ h w=0 := by
  let p := back (m:=N) (n:=2) h
  obtain ⟨c,pc⟩ : ∃ c : k,p=c • γ.rep := by
    by_cases z : p=0
    · exact ⟨0,by simp [z]⟩
    obtain ⟨c,_,eq⟩ := Pencil.binaryProportional γ.rep_ne_zero z par
    exact ⟨c,eq⟩
  unfold deletedOneRay scalarPiece phaseSum
  apply mul_eq_zero_of_right
  apply sum_eq_zero;intro a _
  apply sum_eq_zero;intro b _
  apply sum_eq_zero;intro x _
  apply ite_eq_right
  rintro ⟨⟨first,_⟩,_,_,ht⟩
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp (γ.submodule_eq ▸ ht)
  let r := b/(a+b)
  change s • γ.rep=back (m:=N) (n:=2) x+r • p at hs
  have eq : back (m:=N) (n:=2) x=(s-r*c) • γ.rep := by
    rw [pc,smul_smul] at hs
    rw [sub_smul,hs,add_sub_cancel_right]
  rw [←regularDirection_mask] at first
  change regularDirection P (back (m:=N) x) at first
  rw [eq] at first
  by_cases z : s-r*c=0
  · exact regularDirection_zero P (by simpa [z] using first)
  exact ((mem_deletedDirections P γ).mp bad) ((regularDirection_smul P _ z).mp first)

end DimensionGrowth.RegularRadical
