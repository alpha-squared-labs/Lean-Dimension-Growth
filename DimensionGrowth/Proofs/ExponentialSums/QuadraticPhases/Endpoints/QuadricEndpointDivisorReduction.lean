/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Flags
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricHyperplanes
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputFlagDescent

/-! Specialization of the entire marked endpoint divisor in the quadric-span count in effective
rank at least ten. The product may acquire several residue-field Frobenius orbits. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- In compatible integral models, the reduction of a cleared product
equation tests every reduced factor. The factors may be defined over an
extension of the reduced coefficient field. -/
theorem quadricEndpointProduct_reduction {R B k : Type*} [CommRing R] [CommRing B] [Field k]
    {n m : ℕ} (j : R →+* B) (φ : R →+* k) (ρ : B →+* Alg k)
    (over : ρ.comp j = (algebraMap k (Alg k)).comp φ)
    (D : Poly R n) (L : Fin m → Poly B n) (a : B)
    (product : C a * map j D = ∏ i, L i) (good : ρ a ≠ 0) (x : Vec (Alg k) n) :
    eval x (geometric (map φ D)) ≠ 0 ↔ ∀ i, eval x (map ρ (L i)) ≠ 0 := by
  have eq := congrArg (fun f : Poly B n ↦ eval x (map ρ f)) product
  simp only [map_mul,map_prod,map_C,eval_C,map_map,over] at eq
  have lhs : eval x (geometric (map φ D)) =
      eval x (map ((algebraMap k (Alg k)).comp φ) D) := by rw [geometric,map_map]
  rw [lhs]
  calc
    _ ↔ ρ a * eval x (map ((algebraMap k (Alg k)).comp φ) D) ≠ 0 :=
      ⟨mul_ne_zero good, right_ne_zero_of_mul⟩
    _ ↔ _ := by rw [eq]; simp [Finset.prod_ne_zero_iff]

/-- The submitted split pair is evaluated on the original ground equation
of its two factors. The original normal hyperplane is deleted separately. -/
theorem SplitQuadricEndpointPair.open_eq_reducedDivisor {R B k : Type} [CommRing R] [CommRing B] [Field k]
    {n r : ℕ} {G : Poly (Alg k) n} {A S H : Submodule (Alg k) (Vec (Alg k) n)}
    (p : SplitQuadricEndpointPair G A S H r)
    (j : R →+* B) (φ : R →+* k) (ρ : B →+* Alg k)
    (over : ρ.comp j = (algebraMap k (Alg k)).comp φ)
    (D : Poly R n) (L : Fin 2 → Poly B n) (a : B)
    (product : C a * map j D = ∏ i, L i) (good : ρ a ≠ 0)
    (first : ∀ x, x ∈ p.first ↔ eval x (map ρ (L 0)) = 0)
    (second : ∀ x, x ∈ p.second ↔ eval x (map ρ (L 1)) = 0) :
    quadricMarkedEndpointOpen G A S H r (some p) =
      {x | x ∉ H ∧ eval x (geometric (map φ D)) ≠ 0} := by
  ext x
  change (x ∉ H ∧ x ∉ p.first ∧ x ∉ p.second) ↔ _
  rw [Set.mem_ofPred_eq,quadricEndpointProduct_reduction j φ ρ over D L a product good x]
  simp only [first,second,Fin.forall_fin_two]

/-- Three geometric hyperplanes cut out the split marked open.
Its complexity is uniform in the field, cubic and both flags. -/
theorem SplitQuadricEndpointPair.admissible {k : Type} [Field k] {n r : ℕ} {G : Poly (Alg k) n}
    {A S : Submodule (Alg k) (Vec (Alg k) n)} {H : Submodule k (Vec k n)}
    (p : SplitQuadricEndpointPair G A S (baseSpace H) r) :
    admissibleOpen (baseSpace H) (quadricMarkedEndpointOpen G A S (baseSpace H) r (some p)) (n+4) := by
  cases n with
  | zero => have := p.firstHyperplane; omega
  | succ n =>
    let V := [baseSpace H,p.first,p.second]
    have dim : ∀ U ∈ V, finrank (Alg k) U = n := by
      intro U hU
      rcases List.mem_cons.mp hU with rfl|mem
      · exact Nat.add_right_cancel p.otherFlag.2.2.1
      rcases List.mem_cons.mp mem with rfl|last
      · exact Nat.add_right_cancel p.firstHyperplane
      obtain rfl : U = p.second := List.mem_singleton.mp last
      exact Nat.add_right_cancel p.secondHyperplane
    choose P degree _ _ zeros using fun (U : Submodule (Alg k) (Vec (Alg k) (n+1))) (h : U ∈ V) ↦
      hyperplaneFactor U (dim U h) 0 (by simp)
    let h₀ : baseSpace H ∈ V := by simp [V]
    let h₁ : p.first ∈ V := by simp [V]
    let h₂ : p.second ∈ V := by simp [V]
    let chart : Chart (Alg k) (n+1) := ⟨[],[P _ h₀,P _ h₁,P _ h₂]⟩
    have bounded : chart.bounded 3 := by simp [chart,Chart.bounded,degree]
    have setEq : quadricMarkedEndpointOpen G A S (baseSpace H) r (some p) = chart.carrier := by
      ext x
      change (x ∉ baseSpace H ∧ x ∉ p.first ∧ x ∉ p.second) ↔ _
      simp [chart,Chart.carrier]
      exact and_congr (not_congr (Set.ext_iff.mp (zeros _ h₀) x)) (and_congr
        (not_congr (Set.ext_iff.mp (zeros _ h₁) x)) (not_congr (Set.ext_iff.mp (zeros _ h₂) x)))
    refine ⟨setEq ▸ Chart.complexity_carrier bounded,V,h₀,by simp [V],fun U h ↦ by rw [dim U h],?_,?_⟩
    · ext x
      change (x ∉ baseSpace H ∧ x ∉ p.first ∧ x ∉ p.second) ↔ ∀ U ∈ V, x ∉ U
      simp [V]
    · intro σ x
      have mem (U : Submodule (Alg k) (Vec (Alg k) (n+1)))
          (stable : extendVec (n:=n+1) σ.toRingHom '' (U : Set _) = (U : Set _)) :
          extendVec σ.toRingHom x ∈ U ↔ x ∈ U := by
        rw [← SetLike.mem_coe,←stable]
        constructor
        · rintro ⟨z,hz,eq⟩
          have ex : z=x := funext fun i ↦ σ.injective (congrFun eq i)
          exact ex ▸ hz
        · exact fun hx ↦ ⟨x,hx,rfl⟩
      change (extendVec σ.toRingHom x ∉ baseSpace H ∧ _ ∧ _) ↔ (x ∉ baseSpace H ∧ _ ∧ _)
      simp only [mem _ (congrArg SetLike.coe (geometricPlaneAction_baseSpace σ H)),
        mem _ (p.firstStable σ),mem _ (p.secondStable σ)]

end DimensionGrowth
