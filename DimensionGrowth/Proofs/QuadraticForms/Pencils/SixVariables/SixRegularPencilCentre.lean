/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularScalarMoment
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil
import all DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourier

/-! The original two-scalar transform of the regular six-variable pencil.
Completing the six tangent squares leaves the rational phase on the two
normal coordinates, with both translated endpoint conditions. -/
@[expose] public noncomputable section
open Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.SixRegularPencil
variable {k : Type} [Field k] [Fintype k]

def regularAt (P : Pencil k 6) (t : Vec k 2) : Prop := (P.matrix t).det≠0

def endpointPair (P : Pencil k 6) (p : Vec k 2) (ρ : k) (t : Vec k 2) : Prop :=
  regularAt P (t-ρ • p) ∧ regularAt P (t+(1-ρ) • p)

def gauss (ψ : AddChar k ℂ) (P : Pencil k 6) (t : Vec k 2) : ℂ :=
  ∑ x : Vec k 6,ψ (quad (P.matrix t) x)

theorem gauss_norm (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (P : Pencil k 6)
    {t : Vec k 2} (reg : regularAt P t) : ‖gauss ψ P t‖=residueSize k^3 := by
  have bound := nonsingularScaledQuadratic_norm ψ nt odd (P.matrix t) ((P.sym₀.smul _).add
    (P.sym₁.smul _))
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr reg)) 1 one_ne_zero 0
  simpa [gauss,phaseSum,dot,show (6:ℝ)/2=3 by norm_num] using bound

def completed (ψ : AddChar k ℂ) (P : Pencil k 6) (σ : k) (v : Vec k 6) (l : Vec k 2)
    (t : Vec k 2) : ℂ :=
  gauss ψ P t*ψ (σ*pencilPhase P (σ⁻¹ • v) (σ⁻¹ • l) t)

theorem fixed_normal [NeZero (2:k)] (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (P : Pencil k 6) {F : Poly k (6+2)}
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot
      (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (f : Vec k (6+2)) {σ : k} (ns : σ≠0) {t : Vec k 2} (reg : regularAt P t) :
    (∑ x : Vec k 6,ψ (σ*eval (Fin.append x t) F+dot f (Fin.append x t)))=
      completed ψ P σ (front f) (back (m:=6) f) t := by
  let b : Vec k 6 := fun i ↦ eval t (P.b i)
  let v := front (n:=2) f
  let l := back (m:=6) f
  let y := b+σ⁻¹ • v
  let c := σ/2
  have norm (x : Vec k 6) : σ*eval (Fin.append x t) F+dot f (Fin.append x t)=
      σ*quad (P.matrix t) x+2*dot (c • y) x+(σ*eval t P.C+dot l t) := by
    rw [model,dot_append (s:=6) (b:=2)]
    change σ*(quad (P.matrix t) x+b ⬝ᵥ x+eval t P.C)+(v ⬝ᵥ x+l ⬝ᵥ t)=
      σ*quad (P.matrix t) x+2*((c • (b+σ⁻¹ • v)) ⬝ᵥ x)+(σ*eval t P.C+l ⬝ᵥ t)
    simp only [smul_dotProduct,smul_eq_mul,add_dotProduct,c]
    field_simp [ns,NeZero.ne (2:k)]
    <;> ring
  simp_rw [norm]
  rw [nineTangent_completeSquare ψ nt odd (P.matrix t)
    ((P.sym₀.smul _).add (P.sym₁.smul _)) reg σ ns]
  change gauss ψ P t*ψ _=gauss ψ P t*ψ _
  congr 2
  have scale : quad (P.matrix t)⁻¹ (c • y)=c^2*quad (P.matrix t)⁻¹ y := by
    change (c • y) ⬝ᵥ (P.matrix t)⁻¹ *ᵥ (c • y)=c^2*(y ⬝ᵥ (P.matrix t)⁻¹ *ᵥ y)
    rw [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]; ring
  rw [scale]
  change σ*eval t P.C+l ⬝ᵥ t-c^2*quad (P.matrix t)⁻¹ y/σ=
    σ*(eval t P.C+(σ⁻¹ • l) ⬝ᵥ t-(4:k)⁻¹*quad (P.matrix t)⁻¹ y)
  rw [smul_dotProduct,smul_eq_mul]
  dsimp only [c]
  have four : (4:k)≠0 :=
    by rw [show (4:k)=2*2 by ring]; exact mul_ne_zero (NeZero.ne _) (NeZero.ne _)
  field_simp [ns,NeZero.ne (2:k),four]
  <;> ring

/-- The regular-centre part before the common two-scalar normalization.
The point of summation here is the first original endpoint. -/
def regularPair (ψ : AddChar k ℂ) (F : Poly k (6+2)) (P : Pencil k 6) (h w : Vec k (6+2))
    (σ ρ : k) : ℂ :=
  phaseSum ψ {x | regularAt P (back (m:=6) x) ∧ regularAt P (back (m:=6) (x+h)) ∧
      regularAt P (back (m:=6) (x+ρ • h))}
    (fun x ↦ ((1-ρ)*σ)*eval x F+(ρ*σ)*eval (x+h) F+dot w x)

theorem regularPair_formula [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ) (nt : ψ≠1)
    (odd : ringChar k≠2) {F : Poly k (6+2)} (hom : F.IsHomogeneous 3) (P : Pencil k 6)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot
      (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (h w : Vec k (6+2)) (σ ρ : k) (ns : σ≠0) :
    let U := σ*ρ*(1-ρ)
    let f := w+U • gradientAt F h
    regularPair ψ F P h w σ ρ=ψ (U*(1-2*ρ)*eval h F-ρ*dot w h)*
      ∑ t : Vec k 2,if regularAt P t ∧ endpointPair P (back (m:=6) h) ρ t then
        completed ψ P σ (front f) (back (m:=6) f) t else 0 := by
  intro U f
  let D := U*(1-2*ρ)*eval h F-ρ*dot w h
  let on (t : Vec k 2) := regularAt P t ∧ endpointPair P (back (m:=6) h) ρ t
  have centre : regularPair ψ F P h w σ ρ=ψ D*phaseSum ψ {x | on (back (m:=6) x)}
      (fun x ↦ σ*eval x F+dot f x) := by
    unfold regularPair phaseSum
    rw [←Equiv.sum_comp (Equiv.subRight (ρ • h)),Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    have plus : x-ρ • h+h=x+(1-ρ) • h := by rw [sub_smul,one_smul]; abel
    have test : (regularAt P (back (m:=6) (x-ρ • h)) ∧ regularAt P (back (m:=6) (x-ρ • h+h)) ∧
        regularAt P (back (m:=6) (x-ρ • h+ρ • h))) ↔ on (back (m:=6) x) := by
      rw [plus,sub_add_cancel]
      change (_ ∧ _ ∧ _) ↔ _ ∧ _ ∧ _
      exact ⟨fun v ↦ ⟨v.2.2,v.1,v.2.1⟩,fun v ↦ ⟨v.2.1,v.2.2,v.1⟩⟩
    simp only [Equiv.subRight_apply,Set.mem_ofPred_eq]
    by_cases yes : on (back (m:=6) x)
    · rw [if_pos (test.mpr
      yes),if_pos yes,plus,cubicRegularPair_centre hom,AddChar.map_add_eq_mul,mul_comm]
    · rw [if_neg (fun v ↦ yes (test.mp v)),if_neg yes,mul_zero]
  rw [centre]
  apply congrArg (ψ D*·)
  unfold phaseSum
  rw [←(Fin.appendEquiv (α:=k) 6 2).sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  have tail (x : Vec k 6) : back (m:=6) (Fin.append x t)=t := funext fun i ↦ Fin.append_right ..
  have append (x : Vec k 6) : (Fin.appendEquiv (α:=k) 6 2) (x,t)=Fin.append x t := rfl
  simp only [append,Set.mem_ofPred_eq,tail]
  by_cases hit : on t
  · simp only [hit,if_true,show regularAt P t ∧ endpointPair P (back (m:=6) h) ρ t from hit]
    exact fixed_normal ψ nt odd P model f ns hit.1
  · simp [hit,show ¬(regularAt P t ∧ endpointPair P (back (m:=6) h) ρ t) from hit]

end DimensionGrowth.SixRegularPencil
