/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveZeroCentreChart
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.TransverseQuadricIrreducibility
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreAxisTopSpan

/-! Four independent normal covariables on the three-dimensional zero-centre
stratum away from the special quadric frequency. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)]

private def zeroCentrePoint (p : Vec k 4) (U r : k) (Y : Vec k 3) : Vec k (4+2) :=
  Fin.append (Fin.cons 0 Y-r • p) ![U/r,U/(1-r)]

/-- On the chart q(Y)=αr(1-r), the slopes Y/r determine r and the
original point. A full-dimensional subset therefore gives all three
slopes densely, which excludes every affine-linear constraint in the
four normal coordinates, also for a rank-one q. -/
theorem planeConicFive_zeroCentre_normalDirections (p : Vec k 4) (U α : k) (A : Mat k 3)
    (active : ∃ y,quad A y≠0) (px : p 0≠0) (nu : U≠0) (na : α≠0)
    (T : Set (Vec k (4+2))) (bounded : ∃ b,complexity T b) (big : 3≤affineDim T)
    (points : ∀ q∈T,∃ (r : k) (Y : Vec k 3),r≠0 ∧
      q=Fin.append (Fin.cons 0 Y-r • p) ![U/r,U/(1-r)] ∧ quad A Y=α*r*(1-r)) :
    outputDirections (front (m:=4) (n:=2)) T=⊤ := by
  classical
  let rho : Poly k (4+2) := -X ((0:Fin 4).castAdd 2)*C (p 0)⁻¹
  let P (j : Fin 3) : Poly k (4+2) := (X (j.succ.castAdd 2)+rho*C (p j.succ))*X ((0:Fin 2).natAdd 4)*C U⁻¹
  let read (q : Vec k (4+2)) := fun j ↦ eval q (P j)
  have val (r : k) (Y : Vec k 3) (nr : r≠0) : read (zeroCentrePoint p U r Y)=r⁻¹ • Y := by
    let q := zeroCentrePoint p U r Y
    have first (i : Fin 4) : q (i.castAdd 2)=(Fin.cons 0 Y : Vec k 4) i-r*p i := Fin.append_left _ _ _
    have scalar : q ((0:Fin 2).natAdd 4)=U/r := Fin.append_right _ _ (0:Fin 2)
    have rat : eval q rho=r := by
      simp only [rho,map_mul,map_neg,eval_X,eval_C,first,Fin.cons_zero,zero_sub,neg_neg]
      field_simp
    funext j
    change eval q (P j)=r⁻¹*Y j
    simp only [P,map_mul,map_add,eval_C,eval_X,first,Fin.cons_succ,rat,scalar,sub_add_cancel]
    field_simp
  have recover (r : k) (Y : Vec k 3) (nr : r≠0) (eq : quad A Y=α*r*(1-r)) :
      r*(quad A (r⁻¹ • Y)+α)=α := by
    change r*((r⁻¹ • Y) ⬝ᵥ (A *ᵥ (r⁻¹ • Y))+α)=α
    change Y ⬝ᵥ (A *ᵥ Y)=_ at eq
    rw [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    field_simp
    linear_combination eq
  have inject : Set.InjOn read T := by
    rintro q hq s hs same
    obtain ⟨r,Y,nr,eq,level⟩ := points q hq
    obtain ⟨r',Y',nr',eq',level'⟩ := points s hs
    change q=zeroCentrePoint p U r Y at eq
    change s=zeroCentrePoint p U r' Y' at eq'
    rw [eq,eq',val _ _ nr,val _ _ nr'] at same
    have one := recover _ _ nr level
    have two := recover _ _ nr' level'
    rw [←same] at two
    have nz : quad A (r⁻¹ • Y)+α≠0 := fun zero ↦ na (by simpa only [zero,mul_zero] using one.symm)
    obtain rfl : r=r' := mul_right_cancel₀ nz (one.trans two.symm)
    have yes : Y=Y' := (smul_right_injective _ (inv_ne_zero nr)) same
    rw [eq,eq',yes]
  have projection := constructible_fibre_dimension T bounded P (e:=0) fun y ↦
    dimAtMost_zero_of_finite (Set.Subsingleton.finite fun q h s hs ↦ inject h.1 hs.1 ((funext h.2).trans (funext hs.2).symm))
  have full : 3≤affineDim (read '' T) := by simpa only [Nat.cast_zero,add_zero] using big.trans projection
  let W := outputDirections (front (m:=4) (n:=2)) T
  obtain ⟨q₀,h₀⟩ : T.Nonempty := by
    by_contra! empty
    rw [empty,affineDim,vanishingIdeal_empty,ringKrullDim_eq_bot_of_subsingleton] at big
    exact (by decide : ¬(3:WithBot ℕ∞)≤⊥) big
  have dead : coordinateAnnihilator W=⊥ := by
    apply le_antisymm _ bot_le
    intro l hl
    let u := dot l (front (n:=2) q₀)
    let L := Fin.tail l
    let c := dot l p
    have level (q) (hq : q∈T) : dot l (front (n:=2) q)=u := by
      have h := (mem_coordinateAnnihilator W l).mp hl _ (Submodule.subset_span ⟨q,hq,q₀,h₀,rfl⟩)
      exact sub_eq_zero.mp ((dotProduct_sub ..).symm.trans h)
    let Q : Poly k 3 := C α*(linForm L-C c)-C u*(flagFrameQuadric A+C α)
    have value (t : Vec k 3) : eval t Q=α*(dot L t-c)-u*(quad A t+α) := by
      simp [Q,linForm,dot,flagFrameQuadric_eval]
    have zero : Q=0 := by
      by_contra nz
      have inside : read '' T⊆{t | eval t Q=0} := by
        rintro t ⟨q,hq,rfl⟩
        obtain ⟨r,Y,nr,eq,qu⟩ := points q hq
        change q=zeroCentrePoint p U r Y at eq
        have head : front (n:=2) q=Fin.cons 0 Y-r • p := eq ▸ funext (Fin.append_left _ _)
        have lev := level q hq
        change l ⬝ᵥ _=u at lev
        rw [head,dotProduct_sub,dotProduct_smul] at lev
        have dotY : l ⬝ᵥ Fin.cons 0 Y=dot L Y := by simp [dot,dotProduct,Fin.sum_univ_succ,L,Fin.tail]
        rw [dotY] at lev
        change eval (read q) Q=0
        rw [value,eq,val _ _ nr]
        let t := r⁻¹ • Y
        have scaled : r*(dot L t-c)=u := by
          change r*(L ⬝ᵥ (r⁻¹ • Y)-_)=u
          rw [dotProduct_smul,smul_eq_mul,mul_sub,←mul_assoc,mul_inv_cancel₀ nr,one_mul]
          exact lev
        linear_combination (quad A t+α)*scaled-(dot L t-c)*(recover r Y nr qu)
      have cap := (affineDim_mono inside).trans (affineDim_le_of_dimAtMost (hypersurface_dimAtMost (d:=2) nz))
      exact (by decide : ¬(3:WithBot ℕ∞)≤2) (full.trans cap)
    have every (t : Vec k 3) : α*(dot L t-c)-u*(quad A t+α)=0 := (value t).symm.trans (by rw [zero,map_zero])
    have linear (t : Vec k 3) : dot L t=0 := by
      have neg := every (-t)
      have minus : dot L (-t)= -dot L t := dotProduct_neg ..
      have quadNeg : quad A (-t)=quad A t := by
        change (-t) ⬝ᵥ (A *ᵥ (-t))=t ⬝ᵥ (A *ᵥ t)
        rw [mulVec_neg,neg_dotProduct,dotProduct_neg,neg_neg]
      rw [minus,quadNeg] at neg
      apply (mul_eq_zero.mp (show (2*α)*dot L t=0 by linear_combination every t-neg)).resolve_left
      exact mul_ne_zero (NeZero.ne _) na
    obtain ⟨y,live⟩ := active
    have hu : u=0 := (mul_eq_zero.mp (show u*quad A y=0 by
      have ay := every y
      rw [linear] at ay
      have origin := every 0
      have zquad : quad A 0=0 := by
        change (0:Vec k 3) ⬝ᵥ _=0
        rw [zero_dotProduct]
      rw [zquad,linear] at origin
      linear_combination origin-ay)).resolve_right live
    have hc : c=0 := (mul_eq_zero.mp (show α*c=0 by
      have origin := every 0
      simp only [linear,hu,zero_mul] at origin
      linear_combination -origin)).resolve_left na
    have tail (j : Fin 3) : l j.succ=0 := by
      simpa [dot,dotProduct,Pi.single_apply,L,Fin.tail] using linear (Pi.single j 1)
    have h0 : l 0=0 := (mul_eq_zero.mp (show l 0*p 0=0 by simpa [c,dot,dotProduct,Fin.sum_univ_succ,tail] using hc)).resolve_right px
    change l=0
    exact funext fun i ↦ Fin.cases h0 tail i
  have rk := coordinateAnnihilator_rank W
  rw [dead,finrank_bot,add_zero] at rk
  exact Submodule.eq_top_of_finrank_eq (rk.trans (finrank_fin_fun k).symm)

end DimensionGrowth
