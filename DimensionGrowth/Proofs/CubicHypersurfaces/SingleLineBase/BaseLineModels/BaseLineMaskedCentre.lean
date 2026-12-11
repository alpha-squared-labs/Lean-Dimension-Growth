/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineCentreCorrelation
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.NormalEndpointPairSum

/-! On an extra base displacement at zero output frequency, the original
two endpoint masks identify the entire balanced scalar sum with the
base-plane centre trace. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k] [DecidableEq k]

private theorem baseLine_maskedCentre_grid (A : Vec k 7 →ₗ[k] Vec k 6) (one : finrank k A.ker=1)
    (p : Vec k 4) (off : p 0≠0 ∨ p 1≠0) (base : A (baseLineQuadraticValue p)=0)
    (b r : k) (x : Vec k 4) :
    let H := fun t ↦ A (baseLineQuadraticValue t)
    (((H x≠0 ∧ H (x+p)≠0) ∧ b*r*(b+r)≠0) ∧ b • H x+r • H (x+p)=0) ↔
      (x,b,r)∈baseLineCentreGrid A p := by
  intro H
  let s := b+r
  let u := r/s
  let T := x+u • p
  have centre (ns : s≠0) : s • H T=b • H x+r • H (x+p) := by
    have scale : s*u=r := by dsimp [u];field_simp
    have other : s*(1-u)=b := by rw [mul_sub,mul_one,scale];dsimp [s];ring
    have eq : baseLineQuadraticValue T=
        (1-u) • baseLineQuadraticValue x+u • baseLineQuadraticValue (x+p)-
        (u*(1-u)) • baseLineQuadraticValue p := by
      funext i
      fin_cases i <;> simp [T,baseLineQuadraticValue] <;> ring
    change s • A (baseLineQuadraticValue T)=_
    rw [eq,map_sub,map_add,map_smul,map_smul,map_smul,base,smul_zero,sub_zero,smul_add,smul_smul,smul_smul,other,scale]
  constructor
  · rintro ⟨⟨⟨nx,np⟩,reg⟩,bal⟩
    have ns : s≠0 := right_ne_zero_of_mul reg
    have on := ((baseLineQuotient_zeroFibre A one p off base T).mp
      ((smul_eq_zero.mp ((centre ns).trans bal)).resolve_left ns))
    have plane := on.resolve_right (fun ray ↦ nx ((baseLineQuotient_zeroFibre A one p off base x).mpr
      (Or.inr (show x∈k ∙ p from by
        simpa only [T,add_sub_cancel_right] using
          (k ∙ p).sub_mem ray ((k ∙ p).smul_mem u (Submodule.mem_span_singleton_self p))))))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,reg,plane.1,plane.2,nx,np⟩
  · intro member
    obtain ⟨reg,t₀,t₁,nx,np⟩ := (Finset.mem_filter.mp member).2
    have atT : H T=0 := (baseLineQuotient_zeroFibre A one p off base T).mpr (Or.inl ⟨t₀,t₁⟩)
    exact ⟨⟨⟨nx,np⟩,reg⟩,(centre (right_ne_zero_of_mul reg)).symm.trans (by rw [atT,smul_zero])⟩

private theorem baseLine_adaptedTrace (p c w) (G : Poly k 4) (A : Vec k 7 →ₗ[k] Vec k 6) (ψ : AddChar k ℂ) :
    let H := fun x ↦ A (baseLineQuadraticValue x)
    let f (b r : k) (x : Vec k 4) := ψ (b*eval x G+r*(dot c (H (x+p))+eval (x+p) G)+dot w x)
    (∑ b : k,∑ r : k,∑ x : Vec k 4,if (x,b,r)∈baseLineCentreGrid A p then f b r x else 0)=
      baseLineCentreTrace ψ G A p c w := by
  intro H f
  change _=∑ y ∈ baseLineCentreGrid A p,f y.2.1 y.2.2 y.1
  rw [←Fintype.sum_ite_mem (baseLineCentreGrid A p) (fun y ↦ f y.2.1 y.2.2 y.1),Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  calc
    _ = ∑ b : k, ∑ x : Vec k 4, ∑ r : k,if (x,b,r)∈baseLineCentreGrid A p then f b r x else 0 :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Character orthogonality and the equality of the two masked grids
hold before taking absolute values or choosing a support for the sum. -/
theorem baseLine_extraPoint_maskedCorrelation (F : Poly k 10)
    (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4)) (A : Vec k 7 →ₗ[k] Vec k 6) (one : finrank k A.ker=1)
    (G : Poly k 4) (form : ∀ a x,eval (e.symm (a,x)) F=dot a (A (baseLineQuadraticValue x))+eval x G)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (h l : Vec k 10)
    (off : (e h).2 0≠0 ∨ (e h).2 1≠0) (base : A (baseLineQuadraticValue (e h).2)=0)
    (van : normalCovector e l=0) :
    scalarPiece ψ F {y | A (baseLineQuadraticValue (e y).2)≠0} (fun _ _ b r ↦ b*r*(b+r)≠0) h l=
      baseLineCentreCorrelation ψ F e A h l := by
  let p := (e h).2
  let c := (e h).1
  let w := tangentCovector e l
  let H (x : Vec k 4) := A (baseLineQuadraticValue x)
  let U := {x : Vec k 4 | H x≠0}
  have grid (b r : k) (x : Vec k 4) :
      (((x∈U ∧ x+p∈U) ∧ b*r*(b+r)≠0) ∧ b • H x+r • H (x+p)= -normalCovector e l) ↔
        (x,b,r)∈baseLineCentreGrid A p := by
    rw [van,neg_zero]
    exact baseLine_maskedCentre_grid A one p off base b r x
  let q : ℂ := Fintype.card k
  have nq : q≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have leftEq := normalPair_sumCoordinatesOn F e U H (fun x ↦ eval x G) form ψ nt h l
  have rightEq := baseLineCentreCorrelation_eq ψ nt F e A G form h l
  dsimp only at leftEq rightEq
  rw [ite_eq_left (And.intro off (And.intro base van))] at rightEq
  refine leftEq.trans (Eq.trans ?_ rightEq.symm)
  rw [show (Fintype.card k:ℂ)⁻¹^2*(Fintype.card k:ℂ)^6=(Fintype.card k:ℂ)^4 from by change q⁻¹^2*q^6=q^4;field_simp]
  apply congrArg (q^4*·)
  refine Eq.trans ?_ (baseLine_adaptedTrace p c w G A ψ)
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro x _
  by_cases member : (x,b,r)∈baseLineCentreGrid A p
  · rw [ite_eq_left ((grid b r x).mpr member),ite_eq_left member]
  · rw [ite_eq_right (fun h ↦ member ((grid b r x).mp h)),ite_eq_right member]

end DimensionGrowth
