/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryRegularTrace
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularCentreRows
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularScalarMoment
import all DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums

/-! At fixed nonopposite scalars the regular-centre part of `Claim.largeTernaryBlock` on
the original grid is the arithmetic trace of the `Claim.regularTernaryCentre` phase. -/

public noncomputable section
open Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] {m : ℕ}

/-- Both input masks, the Gauss constant, and the two translated
frequencies are retained in the reduction to the three normal variables. -/
theorem largeTernary_regularPairTrace (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    {F : Poly k (m+3)} (hom : F.IsHomogeneous 3)
    (M : Mat k m) (sym : M.IsSymm) (det : M.det≠0) (B : Fin m → Poly k 3) (C : Poly k 3)
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun z ↦ eval z C) x t)
    (h w : Vec k (m+3)) (a b : k) (den : a+b≠0) :
    let σ := a+b
    let r := b/σ
    let u := σ*r*(1-r)
    let f := w+u • gradientAt F h
    let y := fun z : Vec k (m+3) ↦ back (m:=m) z 0
    let ι := algebraMap k (Alg k)
    let Z := RegularTernaryCentre.phase (((4:k)⁻¹ • M⁻¹).map ι) (fun i ↦ geometric (B i))
      (geometric C) (extendVec ι (front (n:=3) f)) (ι σ) (ι (r*y h)) (ι ((r-1)*y h))
    phaseSum ψ {x | appendMask {z | y z≠0} h x ∧ y (x+r • h)≠0}
      (fun x ↦ a*eval x F+b*eval (x+h) F+dot w x) =
      ψ (u*(1-2*r)*eval h F-r*dot w h) *
        (((quadraticChar k σ:ℂ)^m*(∑ x : Vec k m,ψ (quad M x))) *
          extensionSum Z (Algebra.ofId k (Alg k)) ψ (back (m:=m) f)) := by
  intro σ r u f y ι Z
  let S := {z | y z≠0}
  let off := u*(1-2*r)*eval h F-r*dot w h
  let G := (quadraticChar k σ:ℂ)^m*(∑ x : Vec k m,ψ (quad M x))
  have ha : (1-r)*σ=a := by dsimp [r,σ]; field_simp; ring
  have hb : r*σ=b := by dsimp [r,σ]; field_simp
  have phase (z : Vec k (m+3)) :
      a*eval (z-r • h) F+b*eval (z+(1-r) • h) F+dot w (z-r • h) = σ*eval z F+dot f z+off := by
    simpa only [ha,hb] using cubicRegularPair_centre hom z h w σ r
  have plus (z : Vec k (m+3)) : z-r • h+h=z+(1-r) • h := by rw [sub_smul,one_smul]; abel
  have tail (x : Vec k m) (t : Vec k 3) : y (Fin.append x t)=t 0 := Fin.append_right ..
  have masks (x : Vec k m) (t : Vec k 3) :
      appendMask S h (Fin.append x t-r • h) ∧ y (Fin.append x t-r • h+r • h)≠0 ↔
      t 0*(t 0-r*y h)*(t 0-(r-1)*y h)≠0 := by
    simp only [sub_add_cancel]
    change ((y (Fin.append x t-r • h)≠0 ∧ y (Fin.append x t-r • h+h)≠0) ∧ _) ↔ _
    rw [plus]
    change (((y (Fin.append x t)-r*y h≠0) ∧ (y (Fin.append x t)+(1-r)*y h≠0)) ∧ _) ↔ _
    rw [tail,show t 0+(1-r)*y h=t 0-(r-1)*y h by ring]
    simp only [mul_ne_zero_iff]
    tauto
  change phaseSum ψ {x | appendMask S h x ∧ y (x+r • h)≠0} _=ψ off*(G*_)
  rw [show extensionSum Z (Algebra.ofId k (Alg k)) ψ (back (m:=m) f)=_ from
    largeTernary_regularTrace ((4:k)⁻¹ • M⁻¹) B C (front (n:=3) f) σ (r*y h) ((r-1)*y h) ψ (back f)]
  unfold phaseSum
  rw [←(Equiv.subRight (r • h)).sum_comp,←(Fin.appendEquiv (α:=k) m 3).sum_comp,
    Fintype.sum_prod_type,Finset.sum_comm,mul_sum,mul_sum]
  apply sum_congr rfl
  intro t _
  have app (x : Vec k m) : (Fin.appendEquiv (α:=k) m 3) (x,t)=Fin.append x t := rfl
  simp only [app,Equiv.subRight_apply,Set.mem_ofPred_eq,masks,plus,phase,dot_append (s:=m) (b:=3),model]
  split_ifs with on
  · have active := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp on).1).1
    have each (x : Vec k m) : ψ (σ*quadricZeroCentreModel M B (fun z ↦ eval z C) x t+
        (dot (front f) x+dot (back f) t)+off) =
        ψ off * ψ (σ*quadricZeroCentreModel M B (fun z ↦ eval z C) x t+dot (front f) x+dot (back f) t) := by
      rw [←AddChar.map_add_eq_mul]
      congr 1
      ring
    simp only [each,←mul_sum]
    exact congrArg (ψ off*·) (largeTernary_regularTangent ψ nt odd M sym det B C den _ _ t active)
  · simp

end DimensionGrowth
