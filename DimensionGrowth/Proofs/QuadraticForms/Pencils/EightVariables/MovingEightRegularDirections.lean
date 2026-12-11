/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightPairCentre
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroProjectiveRoots
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import all DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointQuadraticBlock

/-! The regular directions of the moving-pencil count in eight effective variables for which the
projective direction equation is nonzero. The binary quadratic level has at most two points on
each of the three possible directions. -/

@[expose] public noncomputable section
open MvPolynomial Matrix Finset
open scoped Classical
namespace DimensionGrowth.MovingEightPair
variable {k : Type} [Field k]

def directionPolynomial (b : Fin 2 → Poly k 2) (H : Poly k 2) (v : Vec k 3) : Poly k 2 :=
  H*(C (v 1)*X 0-C (v 0)*X 1) - C (v 2)*(X 0*b 1-X 1*b 0)

theorem directionPolynomial_homogeneous (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (hb : ∀ i, (b i).IsHomogeneous 2) (hH : H.IsHomogeneous 2) (v : Vec k 3) :
    (directionPolynomial b H v).IsHomogeneous 3 :=
  (hH.mul (((isHomogeneous_X k 0).C_mul _).sub ((isHomogeneous_X k 1).C_mul _))).sub
    ((((isHomogeneous_X k 0).mul (hb 1)).sub ((isHomogeneous_X k 1).mul (hb 0))).C_mul _)

def movedFrequency (b : Fin 2 → Poly k 2) (H : Poly k 2) (h l : Vec k 8) (U : k) : Vec k 3 :=
  front (n:=5) l+U • output b H (back (m:=3) h)

def binary (u : Vec k 3) : Vec k 2 := ![u 0,u 1]

def regularPoint (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (σ : k) (v : Vec k 3) (u : Vec k 3) : Prop :=
  let t := binary u
  eval t H ≠ 0 ∧ (P.matrix t).det ≠ 0 ∧
    σ • (![u 0*u 2+eval t (b 0),u 1*u 2+eval t (b 1),eval t H] : Vec k 3) = -v

private theorem direction_root (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    {σ : k} {v : Vec k 3} {u : Vec k 3} (live : regularPoint P b H σ v u) :
    eval (binary u) (directionPolynomial b H v) = 0 := by
  let t := binary u
  have r0 := congrFun live.2.2 0
  have r1 := congrFun live.2.2 1
  have r2 := congrFun live.2.2 2
  change σ*(u 0*u 2+eval t (b 0)) = -v 0 at r0
  change σ*(u 1*u 2+eval t (b 1)) = -v 1 at r1
  change σ*eval t H = -v 2 at r2
  simp only [directionPolynomial,map_sub,map_mul,eval_C,eval_X]
  change eval t H*(v 1*u 0-v 0*u 1)-v 2*(u 0*eval t (b 1)-u 1*eval t (b 0))=0
  linear_combination u 0*eval t H*r1-u 1*eval t H*r0-(u 0*eval t (b 1)-u 1*eval t (b 0))*r2

/-- The two normal coordinates determine the scalar centre coordinate on the
regular locus at a fixed scalar and output. -/
theorem regularPoint_injective (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    {σ : k} (ns : σ ≠ 0) {v : Vec k 3} :
    Set.InjOn binary {u | regularPoint P b H σ v u} := by
  intro u hu s hs same
  have nz : binary u ≠ 0 := by
    intro zero
    have det := hu.2.1
    rw [zero] at det
    simp [Pencil.matrix] at det
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  have row (j : Fin 2) (x : Vec k 3) (mem : regularPoint P b H σ v x) :
      σ*(binary x j*x 2+eval (binary x) (b j)) = -v j.castSucc := by
    have eq := congrFun mem.2.2 j.castSucc
    fin_cases j <;> exact eq
  have left := row i u hu
  have right := row i s hs
  rw [←same] at right
  have xi := mul_left_cancel₀ hi (add_right_cancel (mul_left_cancel₀ ns (left.trans right.symm)))
  funext j; fin_cases j
  · exact congrFun same 0
  · exact congrFun same 1
  · exact xi

/-- At nonzero regular centre the three compatibility equations allow at most
six triples (T₁,T₂,X) whenever their binary direction cubic is nonzero. -/
theorem regularPoint_count (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (hb : ∀ i, (b i).IsHomogeneous 2) (hH : H.IsHomogeneous 2)
    {σ : k} (ns : σ ≠ 0) {v : Vec k 3} (nd : directionPolynomial b H v ≠ 0) :
    CardBound {u : Vec k 3 | regularPoint P b H σ v u} 6 := by
  classical
  let D := directionPolynomial b H v
  have hom := directionPolynomial_homogeneous b H hb hH v
  obtain ⟨fin,cap⟩ := zeroDimensional_pointCount _ (hypersurface_dimDegree (d:=0) hom nd (by decide))
  rw [idealPoints_span_form] at fin cap
  let S := {u : Vec k 3 | regularPoint P b H σ v u}
  let R (p : hypersurface D) := {u ∈ S | binary u ∈ k ∙ p.val.rep}
  have nonzero {u} (hu : u ∈ S) : binary u ≠ 0 := by
    intro z
    have det := hu.2.1
    rw [z] at det
    simp [Pencil.matrix] at det
  have covers (u) (hu : u ∈ S) : ∃ p, u ∈ R p := by
    let p := Projectivization.mk k (binary u) (nonzero hu)
    obtain ⟨a,rep⟩ := Projectivization.exists_smul_eq_mk_rep k (binary u) (nonzero hu)
    change (a:k) • binary u = p.rep at rep
    have hit : p ∈ hypersurface D := by
      change eval p.rep D=0
      rw [←rep,hom.eval_smul,direction_root P b H hu,mul_zero]
    refine ⟨⟨p,hit⟩,hu,Submodule.mem_span_singleton.mpr ⟨(a:k)⁻¹,?_⟩⟩
    rw [←rep,inv_smul_smul₀ a.ne_zero]
  have each (p : hypersurface D) : CardBound (R p) 2 := by
    rcases (R p).eq_empty_or_nonempty with empty | ⟨u,hu⟩
    · simp [empty,CardBound]
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hu.2
    have last {x : Vec k 3} (hx : x ∈ S) : σ*eval (binary x) H= -v 2 := congrFun hx.2.2 2
    have nr : eval p.val.rep H ≠ 0 := by
      intro zero
      apply hu.1.1
      rw [←ha,hH.eval_smul,zero,mul_zero]
    have image : binary '' R p ⊆ ({binary u,-binary u} : Set (Vec k 2)) := by
      rintro _ ⟨s,hs,rfl⟩
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hs.2
      have eq := mul_left_cancel₀ ns ((last hs.1).trans (last hu.1).symm)
      rw [←hc,←ha,hH.eval_smul,hH.eval_smul] at eq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_right_cancel₀ nr eq) with h | h
      · exact Or.inl (hc.symm.trans (h ▸ ha))
      · exact Or.inr (by rw [←hc,h,neg_smul,ha]; rfl)
    have inject : Set.InjOn binary (R p) := fun _ h _ g same ↦ regularPoint_injective P b H ns h.1 g.1 same
    have pair := (Set.finite_singleton (-binary u)).insert (binary u)
    have small := (Set.ncard_le_ncard image pair).trans (Set.ncard_insert_le ..)
    rw [inject.ncard_image] at small
    refine ⟨(pair.subset image).of_finite_image inject,?_⟩
    exact_mod_cast (show (R p).ncard ≤ 2 by simpa using small)
  exact (cardBound_of_set_cover (a:=3) ⟨fin,by exact_mod_cast cap⟩ S R covers (by norm_num) each).weaken (by norm_num)

end DimensionGrowth.MovingEightPair
