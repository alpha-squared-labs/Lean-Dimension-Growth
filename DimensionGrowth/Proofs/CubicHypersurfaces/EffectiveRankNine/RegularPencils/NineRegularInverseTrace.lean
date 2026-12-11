/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularScalarMoment
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGraphAmplitude
import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.PolynomialFamilyTwists

/-! The rational phase of the nine-variable fourth-moment argument at a fixed pair of nonopposite
scalars. All nine covectors remain parameters, including the six
completed-square frequencies. -/
@[expose] public noncomputable section
open MvPolynomial Matrix Module
open scoped Classical
namespace DimensionGrowth.NineRegular
variable {k : Type} [Field k]

def phase (A : Mat k 6) (B : Fin 6 → Poly k 2) (c : Poly k 3) (σ ρ p : k) : Phase k (6+3) 3 where
  domain _ := {t | momentMask (algebraMap k (Alg k) ρ) (algebraMap k (Alg k) p) t}
  value w t := let η := algebraMap k (Alg k)
    η σ*eval₂Hom η t c + dot (back (m:=6) w) t -
      quad (A.map η) (fun i ↦ η σ*eval₂Hom η ![t 1,t 2] (B i)+front (n:=3) w i)/(η σ*t 0)

private theorem scalar_map {E L : Type} [Field E] [Field L] (ι : k →+* E) (g : E →+* L)
    (A : Mat k 6) (B : Fin 6 → Poly k 2) (c : Poly k 3) (σ : k) (v : Vec E 6) (l t : Vec E 3) :
    g (ι σ*eval₂Hom ι t c+dot l t-quad (A.map ι) (fun i ↦ ι σ*eval₂Hom ι ![t 1,t 2] (B i)+v i)/(ι σ*t 0)) =
      (g.comp ι) σ*eval₂Hom (g.comp ι) (g ∘ t) c+dot (g ∘ l) (g ∘ t)-
        quad (A.map (g.comp ι)) (fun i ↦ (g.comp ι) σ*eval₂Hom (g.comp ι) ![g (t 1),g (t 2)] (B i)+g (v i))/
          ((g.comp ι) σ*g (t 0)) := by
  have pair : (fun i : Fin 2 ↦ g ((![t 1,t 2] : Vec E 2) i))=(![g (t 1),g (t 2)] : Vec L 2) := by funext i;fin_cases i <;> rfl
  simp only [quad,dot,Matrix.mulVec,dotProduct,Matrix.map_apply,map_sub,map_add,map_mul,map_sum,
    map_div₀,MvPolynomial.map_eval₂Hom,pair,RingHom.comp_apply,Function.comp_apply]
  rfl

theorem definedOver (A : Mat k 6) (B : Fin 6 → Poly k 2) (c : Poly k 3) (σ ρ p : k) :
    (phase A B c σ ρ p).definedOver := by
  let η := algebraMap k (Alg k)
  intro g w t
  have fixed (x : k) : g (η x)=η x := g.commutes x
  have own : g.toRingHom.comp η=η := RingHom.ext fixed
  have mask : g (t 0*(t 0-η ρ*η p)*(t 0+(1-η ρ)*η p))=
      g (t 0)*(g (t 0)-η ρ*η p)*(g (t 0)+(1-η ρ)*η p) := by simp only [map_mul,map_sub,map_add,map_one,fixed]
  constructor
  · change g (t 0)*(g (t 0)-η ρ*η p)*(g (t 0)+(1-η ρ)*η p)≠0 ↔ _
    rw [←mask,map_ne_zero_iff _ g.injective]
    rfl
  · intro _
    refine ⟨?_,(map_one g).symm⟩
    have eq := scalar_map η g.toRingHom A B c σ (front (n:=3) w) (back (m:=6) w) t
    rw [own] at eq
    exact eq.symm

/-- Evaluation on every finite extension gives exactly the `Claim.twoOutputMoment`
sum on the three retained hyperplane complements. -/
theorem extensionTrace {E : Type} [Field E] [Fintype E] [Algebra k E] [FiniteDimensional k E]
    (ι : E →ₐ[k] Alg k) (ψ : AddChar k ℂ) (A : Mat k 6) (B : Fin 6 → Poly k 2) (c : Poly k 3)
    (σ ρ p : k) (w : Vec E (6+3)) :
    extensionSum (phase A B c σ ρ p) ι ψ w =
      inverseSum (extendChar ψ) (A.map (algebraMap k E)) (fun i ↦ map (algebraMap k E) (B i))
        (map (algebraMap k E) c) (algebraMap k E σ) (algebraMap k E ρ) (algebraMap k E p)
        (front (n:=3) w) (back (m:=6) w) := by
  let η := algebraMap k E
  let η' := algebraMap k (Alg k)
  have co : ι.toRingHom.comp η=η' := RingHom.ext ι.commutes
  have inv (x : E) : geometricValue ι (ι x)=x := Function.leftInverse_invFun ι.injective x
  unfold extensionSum inverseSum phaseSum
  apply Finset.sum_congr rfl
  intro t _
  have test : ι (t 0*(t 0-η ρ*η p)*(t 0+(1-η ρ)*η p))=
      ι (t 0)*(ι (t 0)-η' ρ*η' p)*(ι (t 0)+(1-η' ρ)*η' p) := by
    simp only [map_mul,map_sub,map_add,map_one,show ∀ x,ι (η x)=η' x from ι.commutes]
  have mask : extendVec ι.toRingHom t ∈ (phase A B c σ ρ p).domain (extendVec ι.toRingHom w) ↔ momentMask (η ρ) (η p) t := by
    change ι (t 0)*(ι (t 0)-η' ρ*η' p)*(ι (t 0)+(1-η' ρ)*η' p)≠0 ↔ _
    rw [←test]
    exact map_ne_zero ι
  rw [mask]
  change (if momentMask (η ρ) (η p) t then _ else 0) = (if momentMask (η ρ) (η p) t then _ else 0)
  split_ifs
  · have eq := scalar_map η ι.toRingHom A B c σ (front (n:=3) w) (back (m:=6) w) t
    rw [co] at eq
    have unit : geometricValue ι (1:Alg k)=1 := (congrArg (geometricValue ι) ι.map_one.symm).trans (inv 1)
    change (quadraticChar E (geometricValue ι 1):ℂ)*extendChar ψ (geometricValue ι _) = _
    rw [unit,map_one,Int.cast_one,one_mul]
    apply congrArg (extendChar (E:=E) ψ)
    simp only [eval_map]
    exact (congrArg (geometricValue ι) eq.symm).trans (inv _)
  · rfl

end DimensionGrowth.NineRegular
