/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarDilationMarkedRows
public import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarDilationUniformCell

/-! Uniform lissity on the whole base of varying invertible scales for
the canonical tree of an arbitrary bounded original graph. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
open BettiPhaseGraph BettiIncidenceBaseChange EllipticArtinSchreier Deligne KummerSign
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

/-- The geometric coefficient embedding, the bound on the original graph
and a single characteristic threshold suffice for all smooth integral
scalar bases, characters, positive precisions and compactifications. -/
theorem largePrime_constantGraph_scaledRows (ι : Coeff →+* ℂ) (b : ℕ) :
    ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
      ∀ (n : ℕ) (A : Phase k 0 n), A.bounded b → ∀ (ψ : AddChar k ℂ), ψ ≠ 1 →
      ∀ (S : Type) [CommRing S] [IsDomain S] [Algebra (Alg k) S] [Algebra.Smooth (Alg k) S] [Algebra k S]
        (c : Sˣ) [Algebra k (markedChartRing S ((1 : Fin 2).natAdd n))]
        [Nontrivial (markedChartRing S ((1 : Fin 2).natAdd n))],
        (∀ x : k, algebraMap k (markedChartRing S ((1 : Fin 2).natAdd n)) x =
          algebraMap (Poly S (n+2)) (markedChartRing S ((1 : Fin 2).natAdd n)) (C (algebraMap k S x))) →
      ∀ (J : CompactificationOf (Over.mk (markedChartStructure S ((1 : Fin 2).natAdd n))))
        (et : Algebra.Etale (markedChartRing S ((1 : Fin 2).natAdd n))
          (Cover (algebraMap (Poly S (n+2)) (markedChartRing S ((1 : Fin 2).natAdd n)) (X ((1 : Fin 2).natAdd n)))))
        (i : ℤ) (d : ℕᵒᵖ),
        let T := (canonicalSupportCut (Alg k) (graph (A.domain 0) (A.value 0) (A.unit 0)) ((n+2)+1)).pull
          (componentSelectorFibreMap (n+2) (algebraMap (Alg k) S))
        let σ := T.pull (markedChartOpen S ((1 : Fin 2).natAdd n))
        let L := algebraMap (Poly S (n+2)) (markedChartRing S ((1 : Fin 2).natAdd n))
        IsFiniteTypeLocallyConstant (characterOrder ι ψ) (Spec (.of S)).smallEtaleTopology
          (PhasePair.relativeCompactCohomology (characterOrder ι ψ) (markedChartStructure S ((1 : Fin 2).natAdd n))
            J ((selectedOrderDiagram (L (C (c:S))*L (X ((0 : Fin 2).natAdd n))) (L (X ((1 : Fin 2).natAdd n)))
              σ ι ψ et).obj d) i) := by
  classical
  obtain ⟨F,_,graphs⟩ := uniformGraphSelectorCells ι b 1
  obtain ⟨B,cells⟩ := largePrime_scaledOriginalCells b F
  refine ⟨max B 2,fun k _ _ large n A size ψ nt S _ _ _ _ _ c _ _ ground J et i d ↦ ?_⟩
  let Z := (Set.univ : Set (Vec (Alg k) 0))
  have singleton : Z = {0} := Set.ext (fun x ↦ ⟨fun _ ↦ Subsingleton.elim _ _,fun _ ↦ Set.mem_univ _⟩)
  have cx : complexity Z 1 := by
    let U : Chart (Alg k) 0 := ⟨[],[]⟩
    have eq : U.carrier = Z := by ext; simp [U,Z,Chart.carrier]
    simpa only [eq] using Chart.complexity_carrier (show U.bounded 0 by simp [U,Chart.bounded])
  have cl : algebraicSet Z := by
    apply Set.eq_univ_of_forall
    exact fun x f hf ↦ hf x (Set.mem_univ _)
  have maximal : (vanishingIdeal (Alg k) Z).IsMaximal := singleton ▸ inferInstance
  have dim : affineDim Z = (0:ℕ) := by simpa [Z] using (affineDim_univ (k:=Alg k) 0)
  have top : topComponent Z Z 0 := ⟨cl,inferInstance,dim,fun x hx f hf ↦ hf x hx⟩
  let Q : PrimeSpectrum (Poly (Alg k) 0) := ⟨vanishingIdeal (Alg k) Z,top.2.1⟩
  let η : (Poly (Alg k) 0 ⧸ Q.asIdeal) →+* Alg k := Ideal.Quotient.lift _ (eval 0) (fun f hf ↦ hf 0 (Set.mem_univ _))
  let β := (algebraMap (Alg k) S).comp η
  have odd : ringChar k ≠ 2 := by omega
  obtain ⟨s,θ,D,T,nz,_,_,tree,_⟩ := graphs k 0 n A size odd ψ nt Z Z 0 cx dim top
  have good : eval (0 : Vec (Alg k) 0) D ≠ 0 := fun bad ↦ nz (fun x _ ↦ (Subsingleton.elim x 0) ▸ bad)
  have fibre := tree.2 (0 : Vec (Alg k) 0) η rfl good
  have base : (T.pull (componentSelectorFibreMap (n+2) β)) =
      (canonicalSupportCut (Alg k) (graph (A.domain 0) (A.value 0) (A.unit 0)) ((n+2)+1)).pull
        (componentSelectorFibreMap (n+2) (algebraMap (Alg k) S)) := by
    rw [←fibre,OpenClosedCut.pull_comp]
    congr 1
    change Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [←Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (fun x ↦ (MvPolynomial.map_map η (algebraMap (Alg k) S) x).symm)))
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing (Alg k) S
  dsimp only
  rw [←base]
  exact scaledMarkedGraph_lisseRows A s θ Q D β c T ι ψ tree ground odd
    (fun a ↦ cells k 0 n size.1.1 (by omega) s a θ Q maximal S β c) et J i d
end DimensionGrowth.Fourier
