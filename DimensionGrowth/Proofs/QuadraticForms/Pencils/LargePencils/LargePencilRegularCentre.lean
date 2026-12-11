/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayTangentSum
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroFiniteTables
import all DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayRankRows

/-! The count for large regular binary pencils. For each nonopposite scalar pair, integrate the
tangent variables at the original regular normal centres. Both endpoint determinants are retained. -/

@[expose] public noncomputable section
open Finset Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.Pencil
open ZeroCentre (regularMember)
variable {k : Type} [Field k] [Fintype k] {m : ℕ}

def regularCentrePiece (ψ : AddChar k ℂ) (F : Poly k (m+2)) (P : Pencil k m)
    (h w : Vec k (m+2)) : ℂ :=
  scalarPiece ψ F {x | regularMember P (back x)} (fun h x a b ↦
    a*b*(a+b)≠0 ∧ regularMember P (back (x+(b/(a+b)) • h))) h w

/-- Translate both endpoint tests together and integrate the tangent block.
The retained normal centre and the two endpoints may have different tests. -/
theorem normalCentre_fixedPair_dimension {d : ℕ} [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ)
    {F : Poly k (m+d)} (hom : F.IsHomogeneous 3) (mask keep : Vec k d → Prop) (h w : Vec k (m+d))
    (a b : k) (den : a+b≠0) :
    let r := b/(a+b)
    let u := (a+b)*r*(1-r)
    let f := w+u • gradientAt F h
    let S := {x | mask (back (m:=m) (n:=d) x)}
    phaseSum ψ {x | appendMask S h x ∧ keep (back (x+r • h))}
      (fun x ↦ a*eval x F+b*eval (x+h) F+dot w x) =
      ψ (u*(1-2*r)*eval h F-r*dot w h) * ∑ t : Vec k d,
        if keep t ∧ (mask (t-r • back (m:=m) h) ∧ mask (t+(1-r) • back (m:=m) h)) then
          (∑ x : Vec k m,ψ ((a+b)*eval (Fin.append x t) F + dot (front (n:=d) f) x + dot (back (m:=m) f) t)) else 0 := by
  intro r u f S
  let off := u*(1-2*r)*eval h F-r*dot w h
  have ha : (1-r)*(a+b)=a := by dsimp [r]; field_simp; ring
  have hb : r*(a+b)=b := by dsimp [r]; field_simp
  have phase (x : Vec k (m+d)) :
      a*eval (x-r • h) F+b*eval (x+(1-r) • h) F+dot w (x-r • h) =
        (a+b)*eval x F+dot f x+off := by
    simpa only [ha,hb] using cubicRegularPair_centre hom x h w (a+b) r
  have plus (x : Vec k (m+d)) : x-r • h+h=x+(1-r) • h := by rw [sub_smul,one_smul]; abel
  have tail (x : Vec k m) (t : Vec k d) : back (m:=m) (Fin.append x t)=t := funext fun i ↦ Fin.append_right ..
  unfold phaseSum
  rw [←(Equiv.subRight (r • h)).sum_comp,←(Fin.appendEquiv (α:=k) m d).sum_comp,
    Fintype.sum_prod_type,Finset.sum_comm,mul_sum]
  apply sum_congr rfl
  intro t _
  have app (x : Vec k m) : (Fin.appendEquiv (α:=k) m d) (x,t)=Fin.append x t := rfl
  have test (x : Vec k m) : appendMask S h (Fin.append x t-r • h) ↔
      (mask (t-r • back (m:=m) h) ∧ mask (t+(1-r) • back (m:=m) h)) := by
    change mask (back (Fin.append x t-r • h)) ∧
      mask (back (Fin.append x t-r • h+h)) ↔ _
    rw [plus]
    change mask (back (m:=m) (Fin.append x t)-r • back h) ∧
      mask (back (m:=m) (Fin.append x t)+(1-r) • back h) ↔ _
    rw [tail]
  simp only [app,Equiv.subRight_apply,Set.mem_ofPred_eq,sub_add_cancel,tail,test,plus,phase,
    dot_append (s:=m) (b:=d)]
  by_cases yes : keep t ∧ (mask (t-r • back (m:=m) h) ∧ mask (t+(1-r) • back (m:=m) h))
  · simp only [yes.1,yes.2,and_self,ite_true,AddChar.map_add_eq_mul,mul_sum]
    apply sum_congr rfl
    intro x _
    dsimp only [off]
    ring
  · have no := mt And.symm yes
    simp [no,yes]

theorem normalCentre_fixedPair [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ)
    {F : Poly k (m+2)} (hom : F.IsHomogeneous 3) (mask keep : Vec k 2 → Prop) (h w : Vec k (m+2))
    (a b : k) (den : a+b≠0) :
    let r := b/(a+b)
    let u := (a+b)*r*(1-r)
    let f := w+u • gradientAt F h
    let S := {x | mask (back (m:=m) (n:=2) x)}
    phaseSum ψ {x | appendMask S h x ∧ keep (back (x+r • h))}
      (fun x ↦ a*eval x F+b*eval (x+h) F+dot w x) =
      ψ (u*(1-2*r)*eval h F-r*dot w h) * ∑ t : Vec k 2,
        if keep t ∧ (mask (t-r • back (m:=m) h) ∧ mask (t+(1-r) • back (m:=m) h)) then
          rayTangentSum ψ F t (a+b) 1 (front (n:=2) f) (back (m:=m) f) else 0 := by
  simpa only [rayTangentSum,one_smul] using normalCentre_fixedPair_dimension ψ hom mask keep h w a b den

/-- Translation to the barycentre leaves a sum on the original normal plane.
At each retained point the tangent sum has nonsingular quadratic part. -/
theorem regularCentre_fixedPair [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ)
    {F : Poly k (m+2)} (hom : F.IsHomogeneous 3) (P : Pencil k m) (h w : Vec k (m+2))
    (a b : k) (den : a+b≠0) :
    let r := b/(a+b)
    let u := (a+b)*r*(1-r)
    let f := w+u • gradientAt F h
    let S := {x | regularMember P (back (m:=m) (n:=2) x)}
    phaseSum ψ {x | appendMask S h x ∧ regularMember P (back (x+r • h))}
      (fun x ↦ a*eval x F+b*eval (x+h) F+dot w x) =
      ψ (u*(1-2*r)*eval h F-r*dot w h) * ∑ t : Vec k 2,
        if regularMember P t ∧ rayEndpointPair P (back (m:=m) h) r t then
          rayTangentSum ψ F t (a+b) 1 (front (n:=2) f) (back (m:=m) f) else 0 := by
  intro r u f S
  rw [normalCentre_fixedPair ψ hom (regularMember P) (regularMember P) h w a b den]
  congr 1
  apply sum_congr rfl
  intro t _
  by_cases on : regularMember P t ∧ rayEndpointPair P (back (m:=m) h) r t
  · rw [ite_eq_left on,ite_eq_left (show regularMember P t ∧ _ ∧ _ from on)]
  · rw [ite_eq_right on,ite_eq_right (show ¬(regularMember P t ∧ _ ∧ _) from on)]

/-- With both original endpoints retained, fixing the two scalars costs only
the cardinality of the normal plane after the tangent Gauss bound. -/
theorem regularCentre_fixedPair_norm_le [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ)
    (nt : ψ≠1) (odd : ringChar k≠2) {F : Poly k (m+2)} (hom : F.IsHomogeneous 3)
    (P : Pencil k m) (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+
      dot (fun i ↦ eval t (P.b i)) x+eval t P.C) (h w : Vec k (m+2)) (a b : k) (den : a+b≠0) :
    let S := {x | regularMember P (back (m:=m) (n:=2) x)}
    ‖phaseSum ψ {x | appendMask S h x ∧ regularMember P (back (x+(b/(a+b)) • h))}
      (fun x ↦ a*eval x F+b*eval (x+h) F+dot w x)‖ ≤ residueSize k^((m:ℝ)/2+2) := by
  intro S
  let Q := residueSize k
  have pos : 0<Q := Nat.cast_pos.mpr Fintype.card_pos
  rw [regularCentre_fixedPair ψ hom P h w a b den,norm_mul,AddChar.norm_apply,one_mul]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _t : Vec k 2,Q^((m:ℝ)/2) := by
      apply sum_le_sum
      intro t _
      split_ifs with on
      · have rank := rank_of_det_ne_zero on.1
        let f := w+((a+b)*(b/(a+b))*(1-b/(a+b))) • gradientAt F h
        have bd := rayTangent_norm_le ψ nt odd P model t (by simpa using den : (a+b)*1≠0)
          (front (n:=2) f) (back (m:=m) f)
        rw [rank,Fintype.card_fin] at bd
        rwa [show (m:ℝ)-(m:ℝ)/2=(m:ℝ)/2 by ring] at bd
      · simpa only [norm_zero] using Real.rpow_nonneg pos.le ((m:ℝ)/2)
    _ = _ := by
      simp only [sum_const,card_univ,nsmul_eq_mul,Vec,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
      rw [show (m:ℝ)/2+2=2+(m:ℝ)/2 by ring,Real.rpow_add pos,Real.rpow_two]
      rfl

/-- Uniform pointwise bound for the regular part of the normalized transform. -/
theorem regularCentre_norm_le [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ)
    (nt : ψ≠1) (odd : ringChar k≠2) {F : Poly k (m+2)} (hom : F.IsHomogeneous 3)
    (P : Pencil k m) (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+
      dot (fun i ↦ eval t (P.b i)) x+eval t P.C) (h w : Vec k (m+2)) :
    ‖regularCentrePiece ψ F P h w‖ ≤ residueSize k^((m:ℝ)/2+2) := by
  let Q := residueSize k
  have pos : 0<Q := Nat.cast_pos.mpr Fintype.card_pos
  let S := {x | regularMember P (back (m:=m) (n:=2) x)}
  let β := (m:ℝ)/2+2
  let slice (a b : k) := phaseSum ψ {x | appendMask S h x ∧ a*b*(a+b)≠0 ∧
    regularMember P (back (x+(b/(a+b)) • h))} (fun x ↦ a*eval x F+b*eval (x+h) F+dot w x)
  have each (a b : k) : ‖slice a b‖≤Q^β := by
    by_cases live : a*b*(a+b)≠0
    · have den := (mul_ne_zero_iff.mp live).2
      dsimp only [slice]
      rw [show {x | appendMask S h x ∧ a*b*(a+b)≠0 ∧ regularMember P (back (x+(b/(a+b)) • h))} =
          {x | appendMask S h x ∧ regularMember P (back (x+(b/(a+b)) • h))} from
        Set.ext fun x ↦ ⟨fun ⟨s,_,t⟩ ↦ ⟨s,t⟩, fun ⟨s,t⟩ ↦ ⟨s,live,t⟩⟩]
      exact regularCentre_fixedPair_norm_le ψ nt odd hom P model h w a b den
    · simpa only [slice,phaseSum,Set.mem_ofPred_eq,live,false_and,and_false,ite_false,
        sum_const_zero,norm_zero] using Real.rpow_nonneg pos.le β
  change ‖(Fintype.card k:ℂ)⁻¹^2 * ∑ a : k,∑ b : k,slice a b‖≤Q^β
  rw [norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans
    (sum_le_sum fun a _ ↦ (norm_sum_le ..).trans (sum_le_sum fun b _ ↦ each a b))) (sq_nonneg _)).trans_eq
  simp only [sum_const,card_univ,nsmul_eq_mul]
  change Q⁻¹^2*(Q*(Q*Q^β))=Q^β
  field_simp

theorem splitRegularCentre (ψ : AddChar k ℂ) (F : Poly k (m+2)) (P : Pencil k m)
    (h w : Vec k (m+2)) :
    let S := {x | regularMember P (back (m:=m) (n:=2) x)}
    scalarPiece ψ F S (fun _ _ a b ↦ a*b*(a+b)≠0) h w =
      scalarPiece ψ F S (fun h x a b ↦ a*b*(a+b)≠0 ∧
        (P.matrix (back (x+(b/(a+b)) • h))).det=0) h w + regularCentrePiece ψ F P h w := by
  intro S
  unfold regularCentrePiece scalarPiece phaseSum
  rw [←mul_add,←sum_add_distrib]
  apply congrArg (_ * ·)
  refine sum_congr rfl fun a _ ↦ ?_
  rw [←sum_add_distrib]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [←sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases zero : (P.matrix (back (x+(b/(a+b)) • h))).det=0 <;>
    simp [regularMember,zero,S]

/-- For `m ≥ 9`, the nonopposite transform with both endpoint determinants satisfies the
fifth-scale budget in the original parameters. The singular and zero centres use
`Claim.pencilRows`. -/
theorem nonoppositeRows_of_nine (poles : Claim.pencilRows) (m : ℕ) (hm : 9≤m) :
    ∃ (C : ℝ) (d p₀ : ℕ), 0≤C ∧ ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
      ∀ (P : Pencil k m) (F : Poly k (m+2)) (ψ : AddChar k ℂ), ψ≠1 → geoForm 3 F → P.regular →
      (∀ t : Vec (Alg k) 2, t≠0 → 3≤(t 0 • P.M₀.map (algebraMap k (Alg k))+
        t 1 • P.M₁.map (algebraMap k (Alg k))).rank) →
      (∀ x,eval x F=quad (P.matrix (back x)) (front x)+dot (fun i ↦ eval (back x) (P.b i)) (front x)+eval (back x) P.C) →
      let S := {x : Vec k (m+2) | regularMember P (back x)}
      fitsFifth (fun z ↦ if front z=0 then 0 else
        scalarPiece ψ F S (fun _ _ a b ↦ a*b*(a+b)≠0) (front z) (back z)) C d := by
  obtain ⟨C,d,p₀,bounds⟩ := poles m (by omega)
  refine ⟨max 0 C+1,d+((m+2)+(m+2)),max 3 p₀,by positivity,?_⟩
  intro k _ _ char P F ψ nt geo reg rank model S
  have large : 3<ringChar k := (le_max_left ..).trans_lt char
  have nz (i : ℕ) (pos : 0 < i) (hi : i≤3) : (i:k)≠0 := fun eq ↦
    (hi.trans_lt large).not_ge (Nat.le_of_dvd pos ((ringChar.spec k i).mp eq))
  let : NeZero (2:k) := ⟨nz 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨nz 3 (by decide) (by decide)⟩
  have split (x : Vec k m) (t : Vec k 2) := model (Fin.append x t)
  have head (x : Vec k m) (t : Vec k 2) : front (n:=2) (Fin.append x t)=x := funext fun _ ↦ Fin.append_left ..
  have tail (x : Vec k m) (t : Vec k 2) : back (m:=m) (Fin.append x t)=t := funext fun _ ↦ Fin.append_right ..
  simp only [head,tail] at split
  let H (z : Vec k ((m+2)+(m+2))) := if front (n:=m+2) z=0 then 0 else
    regularCentrePiece ψ F P (front z) (back z)
  have high : (9:ℝ)≤m := by exact_mod_cast hm
  have ambient := wholeRow (by omega : 7≤m) H ((m:ℝ)/2+2) 1 (by linarith) (fun z ↦ by
    dsimp only [H]
    split_ifs
    · rw [norm_zero,one_mul]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    · rw [one_mul]
      exact regularCentre_norm_le ψ nt (by omega) geo.1 P split _ _)
  have singular := (bounds k ((le_max_right ..).trans_lt char) P F ψ nt geo reg rank model).1
  have both := fitsFifth_add (le_max_left 0 C) (by norm_num : (0:ℝ)≤1)
    (singular.monoConstant (le_max_right ..)) ambient
  convert both using 2
  rename_i z
  by_cases zero : front (m:=m+2) (n:=m+2) z=0
  · simp only [H,zero,ite_true,add_zero]
  · simp only [H,zero,ite_false]
    exact splitRegularCentre ψ F P (front z) (back z)

end DimensionGrowth.Pencil
