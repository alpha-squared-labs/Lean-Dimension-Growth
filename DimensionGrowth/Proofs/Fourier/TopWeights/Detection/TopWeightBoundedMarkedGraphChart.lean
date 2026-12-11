/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightArithmeticGraphFibres
public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightSmoothParameterOpen

/-! A bounded smooth principal chart retaining the relative signed graph selector
and all its mask data, with simultaneous descent of its mark and entire tree. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial
namespace DimensionGrowth.Deligne
open DimensionGrowth.Fourier DimensionGrowth.Fourier.FiniteParameterChart BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 95000

local notation "loc" I:arg g:arg => Localization.Away (Ideal.Quotient.mk (I) (g))

/-- The degree bound and the selector format are fixed before the finite
field, phase, character, and parameter component. The same tree and all
its cell tests remain available on the smooth cut. -/
theorem uniformSmoothPrincipalGraphChart (ι : Coeff →+* ℂ) (b c : ℕ) :
    ∃ F N : ℕ, ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ) (A : Phase k p n) (ψ : AddChar k ℂ),
      ringChar k ≠ 2 → A.bounded b → ψ ≠ 1 → ∀ (C : Set (Vec (Alg k) p)) (d : ℕ),
      complexity C c → algebraicSet C → ∀ pr : (vanishingIdeal (Alg k) C).IsPrime, affineDim C = d →
      ∀ h : Poly (Alg k) p, h ∉ vanishingIdeal (Alg k) C → h.totalDegree ≤ c →
        let Q : PrimeSpectrum (Poly (Alg k) p) := ⟨vanishingIdeal (Alg k) C,pr⟩
        ∃ (D : Poly (Alg k) p) (s : IntegralPatternFormat F)
          (θ : IntegralPatternRing (p+n+2) F s →+* Alg k)
          (U : OpenClosedCut (Spec (.of (Poly (Poly (Alg k) p ⧸ Q.asIdeal) (n+2))))),
          h ∣ D ∧ D ∉ Q.asIdeal ∧ D.totalDegree ≤ N ∧ SmoothOfRelativeDimension d (Spec.algebraMap (Alg k) (loc Q.asIdeal D)) ∧
          s.2 = Finset.univ ∧ ComponentGraphSelector A s θ Q D U ∧
          ∀ a, originalParameterCellOrderData s a θ Q D ι ψ := by
  classical
  obtain ⟨F,M,select⟩ := uniformGraphSelectorCells ι b c
  choose B smooth using uniformSmoothPrincipalParameterRefinement c
  let budget (j : Fin (c+1) × Fin (c+1)) := B j.1.val j.2.val
  refine ⟨F,c+M+Finset.univ.sup budget,?_⟩
  intro k _ _ p n A ψ odd size nt C d cs closed pr dim h nz degree Q
  have top : topComponent C C d := ⟨closed,pr,dim,fun z hz t ht ↦ ht z hz⟩
  obtain ⟨s,θ,f,U,nf,bf,masks,tree,cells⟩ := select k p n A size odd ψ nt C C d cs dim top
  let char := ringChar k
  have : Fact char.Prime := ⟨CharP.char_is_prime k char⟩
  have : CharP (Alg k) char := charP_of_injective_algebraMap (algebraMap k (Alg k)).injective char
  obtain ⟨D,div,nd,bd,sm⟩ := smooth p d (Alg k) char C cs pr dim (h*f) (pr.mul_notMem nz nf)
  have dp : d ≤ p := by
    exact_mod_cast dim.symm.le.trans ((affineDim_mono (Set.subset_univ C)).trans_eq (affineDim_univ p))
  have pc := cs.1
  let j : Fin (c+1) × Fin (c+1) := (⟨p,by omega⟩,⟨d,by omega⟩)
  have lb : B p d ≤ Finset.univ.sup budget := Finset.le_sup (f:=budget) (Finset.mem_univ j)
  have fd : f ∣ D := (dvd_mul_left ..).trans div
  exact ⟨D,s,θ,U,(dvd_mul_right ..).trans div,nd,bd.trans (Nat.add_le_add ((totalDegree_mul ..).trans (Nat.add_le_add degree bf)) lb),sm,
    masks,⟨tree.1,fun z ρ coord live ↦ tree.2 z ρ coord (fun zero ↦ live (zero_dvd_iff.mp (zero ▸ map_dvd (eval z) fd)))⟩,
    cells D fd nd⟩

variable {k : Type} [Field k] [Fintype k] {p n F : ℕ} (A : Phase k p n) (s : IntegralPatternFormat F)
    (θ : IntegralPatternRing (p+n+2) F s →+* Alg k) (Q : PrimeSpectrum (Poly (Alg k) p)) (D : Poly (Alg k) p)
    (U : OpenClosedCut (Spec (.of (Poly (Poly (Alg k) p ⧸ Q.asIdeal) (n+2)))))
local notation "Ω" => Alg k
local notation "sp" u:arg => Spec.map (CommRingCat.ofHom u)

/-- One finite field realizes the smooth chart, the chosen geometric
point, the relative selector on the whole component, and its exact
specialization at every geometric point of the principal locus. -/
theorem smoothPointedGraphSelector_arithmeticModel (d : ℕ) (nz : D ∉ Q.asIdeal)
    (sm : SmoothOfRelativeDimension d (Spec.algebraMap Ω (loc Q.asIdeal D)))
    (tree : ComponentGraphSelector A s θ Q D U) (z : points Q.asIdeal D) :
    ∃ K : IntermediateField k Ω, FiniteDimensional k K ∧ Finite K ∧
      ∃ (I : Ideal (Poly K p)) (g : Poly K p) (a : (loc I g) →ₐ[K] K)
        (T : OpenClosedCut (Spec (.of (Poly K (p+(n+2)))))),
        let f := Spec.algebraMap K (loc I g)
        I.map (MvPolynomial.map (algebraMap K Ω)) = Q.asIdeal ∧ MvPolynomial.map (algebraMap K Ω) g = D ∧
        principalParameterLocus (k:=k) I g = points Q.asIdeal D ∧ SmoothOfRelativeDimension d f ∧
        ConnectedSpace (Spec (.of (loc I g))) ∧ ConnectedSpace ↥(Limits.pullback f (Spec.algebraMap K (Alg K))) ∧
        extendVec (algebraMap K Ω) (principalPolynomialPointsEquiv I g a).val = z.val ∧
        T.pull (sp (((MvPolynomial.map (σ:=Fin (n+2)) (Ideal.Quotient.mk Q.asIdeal)).comp (jointAsFibre Ω p (n+2))).comp
          (MvPolynomial.map (algebraMap K Ω)))) = U ∧
        ∀ w ∈ principalParameterLocus (k:=k) I g, T.pull (sp (jointParameterEvaluation (K:=K) (n+2) w)) =
          canonicalSupportCut Ω (graph (A.domain w) (A.value w) (A.unit w)) ((n+2)+1) := by
  classical
  obtain ⟨K,fd,fin,I,g,a,T,model,cut,coord,matchTree,fibres⟩ := pointedGraphSelector_arithmeticModel A s θ Q D U tree z
  have eq : principalParameterLocus (k:=k) I g = points Q.asIdeal D := principalParameterLocus_of_baseChange I g _ _ model cut
  subst D
  have : Q.asIdeal.IsPrime := Q.isPrime
  have : IsDomain (loc Q.asIdeal (MvPolynomial.map (algebraMap K Ω) g)) :=
    Localization.Away.isDomain (fun eq ↦ nz (Ideal.Quotient.eq_zero_iff_mem.mp eq))
  have : IsAlgClosure K Ω := ⟨inferInstance,Algebra.IsAlgebraic.tower_top (K:=k) K⟩
  let sq := AffineEtaleStalk.etaleChartBasePullback (polynomialPrincipalChartEquiv I Q.asIdeal model g)
  obtain ⟨conn,gconn⟩ := connected_of_chartBaseChange _ _ _ sq
  exact ⟨K,fd,fin,I,g,a,T,model,rfl,eq,smoothDimension_of_chartBaseChange _ _ _ sq d sm,conn,gconn,
    coord,matchTree,fun w hw ↦ fibres ⟨w,eq ▸ hw⟩⟩

end DimensionGrowth.Deligne
