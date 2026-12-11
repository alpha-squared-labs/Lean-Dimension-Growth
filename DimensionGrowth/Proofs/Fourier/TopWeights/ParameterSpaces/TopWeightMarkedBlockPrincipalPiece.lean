/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightPurePrincipalPiece
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightAffineBlockHomSpectra
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightPointedPrincipalChart
public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightBlockPointTraces

/-! The full `Claim.detectTopWeight` piece on a pointed smooth principal stratum whose
selected residue roots come from finitely many pure blocks. Their weights
at all other coefficient embeddings can differ independently. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology Matrix MvPolynomial
namespace DimensionGrowth.Deligne
open EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

private theorem mem_sum_blockRoots {J : Type*} (t : Finset J) (P : J → Multiset ℂ) (z : ℂ) :
    z ∈ ∑ v ∈ t, P v ↔ ∃ v ∈ t, z ∈ P v := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert v t hv ih => simp [Finset.sum_insert hv,ih]

private theorem sum_blockPowers {J : Type*} (t : Finset J) (P : J → ℕ → Multiset ℂ) (d N : ℕ) :
    Deligne.alternatingRootPowers d N (fun i ↦ ∑ v ∈ t, P v i) =
      ∑ v ∈ t, Deligne.alternatingRootPowers d N (P v) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [Deligne.alternatingRootPowers_zero]
  | @insert v t hv ih => simp only [Finset.sum_insert hv,Deligne.alternatingRootPowers_add,ih]

variable (raw : EtaleData) (ι : Coeff →+* ℂ)
local notation "σ" => withFinitePhaseSpectra (withAffineFibreSpectra (withClosedFibreSpectra (withCompactFibreSpectra raw ι) ι))
local notation "H" => ((σ).withBettiGraphRanks ι).withGeometricRanks ι
variable {k K : Type} [Field k] [Fintype k] [Field K] [Fintype K] [Algebra k K]
    [Algebra K (Alg k)] [IsScalarTower k K (Alg k)] {p n b : ℕ} (I : Ideal (Poly K p)) (g : Poly K p)
    (A : Phase k p n) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2) (desc : A.definedOver)
    (size : A.bounded b) (nt : ψ ≠ 1) (i : ℕ)
local notation "R" => Localization.Away (Ideal.Quotient.mk I g)
local notation "X" => Spec (.of (R))
local notation "f" => Spec.algebraMap K (R)
local notation "S" => principalParameterLocus (k:=k) I g
local notation "coords" a:arg => (principalPolynomialPointsEquiv I g (a)).val
local notation "closedAt" fieldArg:arg a:arg => affineEvaluationClosedPoint (K:=K) (T:=(R)) (L:=(fieldArg)) (a)

variable [LocallyOfFiniteType (Spec.algebraMap K (Localization.Away (Ideal.Quotient.mk I g)))]

variable (d : ℕ) [SmoothOfRelativeDimension d (Spec.algebraMap K (Localization.Away (Ideal.Quotient.mk I g)))] [ConnectedSpace (Spec (.of (Localization.Away (Ideal.Quotient.mk I g))))]
    [ConnectedSpace ↥(Limits.pullback (Spec.algebraMap K (Localization.Away (Ideal.Quotient.mk I g))) (Spec.map (CommRingCat.ofHom (algebraMap K (Alg K)))))]
    (x : GeometricPoint (Spec (.of (Localization.Away (Ideal.Quotient.mk I g)))))
    (a₀ : Localization.Away (Ideal.Quotient.mk I g) →ₐ[K] K)
    (E : Type) [Field E] [Algebra ℚ_[2] E] {l : ℕ} (basis : Module.Basis (Fin l) ℚ_[2] E)
    {T : Type} [Fintype T] (r : T → ℕ)
    (ρ : (t : T) → EtaleFundamentalGroup (Spec (.of (Localization.Away (Ideal.Quotient.mk I g)))) x →* GL (Fin (r t)) E)
    (ct : ∀ t, Continuous (restrictScalarsRep basis (ρ t))) (pos : ∀ t, 0 < r t) (e : E →+* ℂ)
local notation "Fr" y:arg => geometricFrobeniusFamily (f) x (y)
local notation "Z" t:arg y:arg => (((ρ t) (Fr y)).val.charpoly.map e).roots
local notation "W" u:arg v:arg => kroneckerRepresentation (contragredient (ρ u)) (ρ v)
local notation "mark" => affineEvaluationClosedPoint (K:=K) (T:=(R)) (L:=K) a₀

include odd desc size nt pos ct in
/-- The normalized spectra of the off-diagonal Hom pairs and the unmodified
diagonal spectra give the complete End datum in every dimension. Empty
block families give a zero piece, and only the residue evaluations are compared. -/
theorem arithmeticSeed_markedBlockPrincipalPiece
    (pure : ∀ t (θ : E →+* ℂ), (∀ c, θ (algebraMap ℚ_[2] E c) = e (algebraMap ℚ_[2] E c)) →
      ∃ v : ℝ, 0 < v ∧ ∀ y z, (((ρ t) (Fr y)).val.charpoly.map θ).IsRoot z → ‖z‖ = v^residueDegree (f) y.val)
    (same : ∃ v : ℝ, 0 < v ∧ ∀ t z, (((ρ t) (Fr mark)).val.charpoly.map e).IsRoot z → ‖z‖ = v)
    (residue : ∀ (L : Type) [Field L] [Fintype L] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
      (j : L →ₐ[k] Alg k), (∀ c : K, j (algebraMap K L c) = algebraMap K (Alg k) c) →
      ∀ a : (R) →ₐ[K] L, Function.Surjective a →
        ((σ).eigenvalues A ψ j (coords a) i).filter (fun u ↦ ‖u‖ = (residueSize L)^((i:ℝ)/2)) =
          ∑ t : T, Z t (closedAt L a)) :
    TopWeightPiece (H) A ψ i d (S) := by
  classical
  let roots (y : closedPoints (X)) := ∑ t : T, Z t y
  have count (y : closedPoints (X)) : (roots y).card = ∑ t : T, r t := by
    change (∑ t : T, Z t y).card = _
    rw [Multiset.card_sum]
    exact Finset.sum_congr rfl (fun t _ ↦ by
      rw [IsAlgClosed.card_roots_eq_natDegree,Polynomial.natDegree_map,Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin])
  have ranks := arithmeticSeed_principalWeightRank raw ι I g A ψ odd desc size nt i roots residue _ count
  cases isEmpty_or_nonempty T with
  | inl empty => exact Or.inl (fun z hz ↦ by simpa using ranks z hz)
  | inr live =>
    have nz : (∑ t : T, r t) ≠ 0 := (Finset.sum_pos (fun t _ ↦ pos t) Finset.univ_nonempty).ne'
    refine Or.inr ⟨fun z hz ↦ (ranks z hz).trans_ne nz,?_⟩
    obtain ⟨F,alg,tower,compat,degree⟩ := topWeightExtensions_overDefinitionField k K
    let B := BigEtaleSite.containing (X)
    let U := B.obj (X) (BigEtaleSite.contains_containing _)
    have : IsLocallyNoetherian (X) := LocallyOfFiniteType.isLocallyNoetherian (f)
    let J : CompactificationOf (Over.mk (f)) := Classical.choice IsCofiltered.nonempty
    let prime := ringChar K
    have : CharP K prime := ringChar.charP K
    have : Fact prime.Prime := ⟨CharP.char_is_prime K prime⟩
    obtain ⟨q,_,card⟩ := FiniteField.card K prime
    have hp : 2 ≠ prime := by
      have eq := Algebra.ringChar_eq k K
      exact fun h ↦ odd (eq.trans h.symm)
    obtain ⟨P,wts,tate,powers⟩ := affineBlockHom_weightedSpectra B U (f) d (R) (Iso.refl _) (Category.id_comp _)
      J prime q card hp x E basis r ρ ct pos e mark (principalParameter_rationalPoint_degree I g a₀) pure same
    have sz (m : ℕ) (hm : 0 < m) : residueSize (F m).carrier = (residueSize K)^m := by
      change (Fintype.card (F m).carrier : ℝ) = _
      rw [Module.card_eq_pow_finrank (K:=K),degree m hm,Nat.cast_pow,residueSize]
    have first : residueSize (F 1).carrier = residueSize K := (sz 1 Nat.one_pos).trans (pow_one _)
    apply topWeightEndomorphismData_of_compactPowers (H) A ψ i d (S) F (fun m hm ↦ first ▸ sz m hm)
      (fun j ↦ ∑ t : T × T, P t j)
    · intro j _ z hz
      obtain ⟨t,_,ht⟩ := (mem_sum_blockRoots Finset.univ (fun t ↦ P t j) z).mp hz
      rw [first]
      exact wts t j z ht
    · let t := Classical.choice live
      rw [first]
      apply (mem_sum_blockRoots ..).mpr
      exact ⟨(t,t),Finset.mem_univ _,by simpa only [residueSize,Complex.ofReal_natCast] using tate t⟩
    · intro m hm
      let pts := principalParameterFieldPoints I g (F m) (compat m)
      let : Fintype (fieldValuedPoints (f) (F m).carrier) := Fintype.ofEquiv _ pts
      let power (t : T × T) (v : fieldValuedPoints (f) (F m).carrier) :=
        let y := topWeightClosedPointOfFieldPoint (f) (F m).carrier v
        e ((((W t.1 t.2) (Fr y)).val^(m / residueDegree (f) y.val)).trace)
      have atPoint (v : (F m).points (S)) : (F m).endTrace (H) A ψ i v.val = ∑ t, power t (pts v) := by
        let y := topWeightClosedPointOfFieldPoint (f) (F m).carrier (pts v)
        have atResidue := arithmeticSeed_principalClosedPoint_topPowers raw ι I g A ψ odd desc size nt i
          roots residue (F m) (compat m) v
        rw [degree m hm] at atResidue
        change topWeightEndTrace _ _ ((σ).eigenvalues A ψ (F m).embedding v.val i) = _
        simpa only [topWeightEndTrace,atResidue,Multiset.map_map,Function.comp_def,inv_pow] using
          selectedBlock_endPowerTrace r ρ e (Fr y) (roots y) rfl (m / residueDegree (f) y.val)
      rw [←Finset.sum_coe_sort ((F m).points (S)),Finset.sum_congr rfl (fun v _ ↦ atPoint v),
        Finset.sum_comm,sum_blockPowers]
      apply Finset.sum_congr rfl
      intro t _
      rw [Equiv.sum_comp pts (power t),←finsum_eq_sum_of_fintype]
      exact powers t (F m).carrier m hm (degree m hm)

end DimensionGrowth.Deligne
