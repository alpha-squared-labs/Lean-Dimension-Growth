/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAffinePatterns
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonUniversalCompleteIntersection

/-! Integral coefficient spaces for the bounded constructible supports and
function graphs appearing in the Fourier phase. -/
@[expose] public noncomputable section
open MvPolynomial Topology
open scoped Classical
namespace DimensionGrowth.Fourier
open BettiPhaseGraph

/-- All Boolean formats of complexity `b` form one finite type independent
of the field. Its two entries are the number of tests and the accepted masks. -/
abbrev IntegralPatternFormat (b : ℕ) := (t : Fin (b*b+1)) × Finset (Finset (Fin t.val))

abbrev IntegralPatternRing (n b : ℕ) (s : IntegralPatternFormat b) := Marmon.ParameterRing n s.1.val b

variable {n b : ℕ} (s : IntegralPatternFormat b)

def integralPatternTest (n : ℕ) (i : Fin s.1.val) : Poly (IntegralPatternRing n b s) n :=
  affineFromCoefficients (fun a : AffineTerms n b ↦ X (i,a))

/-- Integral equations recover *all* bounded rows on coefficient specialization. -/
theorem integralPatternTest_specialize {R : Type} [CommRing R] (F : Fin s.1.val → Poly R n)
    (deg : ∀ i,(F i).totalDegree≤b) (i : Fin s.1.val) :
    map (Marmon.specializeCoefficients F) (integralPatternTest s n i) = F i := by
  rw [integralPatternTest,map_affineFromCoefficients]
  simpa [Marmon.specializeCoefficients,Function.comp_def] using affineFromCoefficients_recover (F i) (deg i)

def integralPatternLocus (n : ℕ) : Set (PrimeSpectrum (Poly (IntegralPatternRing n b s) n)) :=
  {P | Finset.univ.filter (fun i ↦ integralPatternTest s n i ∈ P.asIdeal) ∈ s.2}

/-- The entire family is constructible over the integer coefficient ring. -/
theorem integralPatternLocus_constructible (n : ℕ) : IsConstructible (integralPatternLocus s n) := by
  let cell (a : Finset (Fin s.1.val)) (i : Fin s.1.val) : Set (PrimeSpectrum (Poly (IntegralPatternRing n b s) n)) :=
    let D : Set _ := PrimeSpectrum.basicOpen (integralPatternTest s n i)
    if i∈a then Dᶜ else D
  have hcell (a) (i) : IsConstructible (cell a i) := by
    by_cases ha : i∈a
    · simpa [cell,ha] using (PrimeSpectrum.isConstructible_basicOpen (f := integralPatternTest s n i)).compl
    · simpa [cell,ha] using (PrimeSpectrum.isConstructible_basicOpen (f := integralPatternTest s n i))
  have mem (a) (i) (P) : P ∈ cell a i ↔ (i∈a ↔ integralPatternTest s n i ∈ P.asIdeal) := by
    by_cases ha : i∈a <;> simp [cell,ha]
  suffices eq : integralPatternLocus s n = ⋃ a ∈ s.2, ⋂ i, cell a i by
    rw [eq]
    exact IsConstructible.biUnion s.2.finite_toSet (fun a _ ↦ IsConstructible.iInter (hcell a))
  ext P
  change (Finset.univ.filter _ ∈ s.2) ↔ _
  simp only [Set.mem_iUnion,Set.mem_iInter,mem,exists_prop]
  constructor
  · intro h
    exact ⟨_,h,fun i ↦ by simp⟩
  · rintro ⟨a,ha,he⟩
    convert ha using 1
    ext i
    simpa using (he i).symm

/-- Inverse image, on `K`-points, of the integral constructible locus under
actual base change by the coefficient point `φ`. -/
def integralPatternFibre {K : Type} [Field K] (φ : IntegralPatternRing n b s →+* K) : Set (Vec K n) :=
  {x | PrimeSpectrum.comap (MvPolynomial.map φ) ⟨RingHom.ker (eval x), RingHom.ker_isPrime _⟩ ∈ integralPatternLocus s n}

theorem complexity_eq_integralPatternFibre {K : Type} [Field K] {S : Set (Vec K n)} (cx : complexity S b) :
    ∃ (s : IntegralPatternFormat b) (φ : IntegralPatternRing n b s →+* K), S = integralPatternFibre s φ := by
  obtain ⟨T,Z,card,deg,_,_,rule⟩ := boundedZeroPatterns cx
  let t : Fin (b*b+1) := ⟨T.card,Nat.lt_succ_of_le card⟩
  let e : Fin t.val ≃ T := T.equivFin.symm
  let F (i : Fin t.val) := (e i).val
  let masks : Finset (Finset (Fin t.val)) := Finset.univ.filter fun a ↦ a.image F ∈ Z
  let s : IntegralPatternFormat b := ⟨t,masks⟩
  let φ : IntegralPatternRing n b s →+* K := Marmon.specializeCoefficients F
  have hs (i : Fin t.val) : map φ (integralPatternTest s n i) = F i :=
    integralPatternTest_specialize s F (fun i ↦ deg _ (e i).property) i
  refine ⟨s,φ,?_⟩
  ext x
  let a : Finset (Fin t.val) := Finset.univ.filter fun i ↦ eval x (F i)=0
  have recover : a.image F = zeroPattern T x := by
    ext f
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨(e i).property,(Finset.mem_filter.mp hi).2⟩
    · intro h
      obtain ⟨hf,hzero⟩ := Finset.mem_filter.mp h
      obtain ⟨i,hi⟩ := e.surjective ⟨f,hf⟩
      have he : F i=f := congrArg Subtype.val hi
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he ▸ hzero⟩,he⟩
  change x ∈ S ↔ Finset.univ.filter (fun i ↦ eval x (map φ (integralPatternTest s n i)) = 0) ∈ masks
  simp only [hs]
  change x ∈ S ↔ a ∈ masks
  simpa [masks,recover] using rule x

abbrev IntegralPhaseFormats (b : ℕ) := IntegralPatternFormat b × IntegralPatternFormat b × IntegralPatternFormat b
abbrev PhaseParameterVariables (p n b : ℕ) (s : IntegralPhaseFormats b) :=
  (Fin s.1.1.val × AffineTerms (p+n) b) ⊕ ((Fin s.2.1.1.val × AffineTerms (p+n+1) b) ⊕ (Fin s.2.2.1.val × AffineTerms (p+n+1) b))

/-- Combine two coefficient points over the integers on their product of affine spaces. -/
theorem combineIntegerCoefficients {I J : Type} {K : Type} [CommRing K]
    (φ : MvPolynomial I ℤ →+* K) (ψ : MvPolynomial J ℤ →+* K) :
    ∃ θ : MvPolynomial (I ⊕ J) ℤ →+* K,
      θ.comp (rename Sum.inl).toRingHom = φ ∧ θ.comp (rename Sum.inr).toRingHom = ψ := by
  let θ := eval₂Hom (Int.castRingHom K) (Sum.elim (fun i ↦ φ (X i)) (fun j ↦ ψ (X j)))
  exact ⟨θ,MvPolynomial.ringHom_ext' (Subsingleton.elim ..) (by intro i; simp [θ]),
    MvPolynomial.ringHom_ext' (Subsingleton.elim ..) (by intro j; simp [θ])⟩

/-- The three sets defining a geometric phase agree with the three fibres
at the same point of the product of the integral coefficient spaces. -/
def IntegralPatternPresentsPhase {k : Type} [Field k] {p n b : ℕ} (A : Phase k p n)
    (s : IntegralPhaseFormats b) (θ : MvPolynomial (PhaseParameterVariables p n b s) ℤ →+* Alg k) : Prop :=
  let W := joint A.domain
  let unpack := fun (f : Vec (Alg k) p → Vec (Alg k) n → Alg k) (x : Vec (Alg k) (p+n)) ↦
    f (fun i ↦ x (i.castAdd n)) (fun i ↦ x (i.natAdd p))
  W = integralPatternFibre s.1 (θ.comp (rename Sum.inl).toRingHom) ∧
  functionGraph W (unpack A.value) = integralPatternFibre s.2.1 (θ.comp ((rename Sum.inr).toRingHom.comp (rename Sum.inl).toRingHom)) ∧
  functionGraph W (unpack A.unit) = integralPatternFibre s.2.2 (θ.comp ((rename Sum.inr).toRingHom.comp (rename Sum.inr).toRingHom))

/-- The support and both regular-function graphs of the *given* bounded
phase come from one coefficient point on one of finitely many integral
families. The graphs are only required to agree on the original domain. -/
theorem boundedPhase_integralPatternFibres {k : Type} [Field k] {p n b : ℕ} (A : Phase k p n) (h : A.bounded b) :
    ∃ (s : IntegralPhaseFormats b) (θ : MvPolynomial (PhaseParameterVariables p n b s) ℤ →+* Alg k),
      IntegralPatternPresentsPhase A s θ := by
  obtain ⟨S,V,U,_,_,_⟩ := h
  obtain ⟨s,φ,hs⟩ := complexity_eq_integralPatternFibre S
  obtain ⟨v,ψ,hv⟩ := complexity_eq_integralPatternFibre V
  obtain ⟨u,χ,hu⟩ := complexity_eq_integralPatternFibre U
  obtain ⟨ρ,hψ,hχ⟩ := combineIntegerCoefficients ψ χ
  obtain ⟨θ,hφ,hρ⟩ := combineIntegerCoefficients φ ρ
  exact ⟨(s,v,u),θ,hs.trans (congrArg (integralPatternFibre s) hφ.symm),
    hv.trans (congrArg (integralPatternFibre v) ((congrArg (fun f ↦ RingHom.comp f (rename Sum.inl).toRingHom) hρ).trans hψ).symm),
    hu.trans (congrArg (integralPatternFibre u) ((congrArg (fun f ↦ RingHom.comp f (rename Sum.inr).toRingHom) hρ).trans hχ).symm)⟩

/-- The conclusion for a single precision-independent budget in clause one. -/
abbrev LisseRankCover {k : Type} [Field k] [Fintype k] {p n : ℕ} (E : EtaleData)
    (A : Phase k p n) (ψ : AddChar k ℂ) (i N : ℕ) : Prop :=
  ∃ parts : List (Set (Vec (Alg k) p)), parts.length ≤ N ∧ (∀ z,∃ S∈parts,z∈S) ∧
    ∀ S∈parts,complexity S N ∧ E.lisse A ψ i S ∧ ∀ x∈S,∀ y∈S,E.rank A ψ x i = E.rank A ψ y i

/-- Fixed-format version of the complete uniform rank and lissity assertion. -/
def IntegralPatternLisseRankCovers (E : EtaleData) : Prop :=
    ∀ b (p n : Fin (b+1)) (s : IntegralPhaseFormats b), ∃ N, ∀ (k : Type) [Field k] [Fintype k]
      (θ : MvPolynomial (PhaseParameterVariables p.val n.val b s) ℤ →+* Alg k)
      (A : Phase k p.val n.val) (ψ : AddChar k ℂ), ringChar k ≠ 2 → A.bounded b →
      IntegralPatternPresentsPhase A s θ → ψ ≠ 1 → ∀ i,LisseRankCover E A ψ i N

/-- The uniform lisse rank cover bound is equivalent to its restriction to each fixed
integral format, with a bound allowed to depend on the two arities and format
but required *before* the residue field, coefficient point, character and degree. -/
theorem uniformLisseRankCover_iff_integralPatternFormats (E : EtaleData) :
    (∀ b, ∃ N, ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ) (A : Phase k p n) (ψ : AddChar k ℂ),
      ringChar k ≠ 2 → A.bounded b → ψ ≠ 1 → ∀ i,LisseRankCover E A ψ i N) ↔
    IntegralPatternLisseRankCovers E := by
  constructor
  · intro uniform b p n s
    obtain ⟨N,good⟩ := uniform b
    exact ⟨N,fun k _ _ _ A ψ odd size _ nt ↦ good k p.val n.val A ψ odd size nt⟩
  · intro byFormat b
    let I := Fin (b+1) × Fin (b+1) × IntegralPhaseFormats b
    choose N good using fun j : I ↦ byFormat b j.1 j.2.1 j.2.2
    refine ⟨Finset.univ.sup N,fun k _ _ p n A ψ odd size nt i ↦ ?_⟩
    obtain ⟨s,θ,matchPhase⟩ := boundedPhase_integralPatternFibres A size
    have arities := size.1.1
    let j : I := (⟨p,by omega⟩,⟨n,by omega⟩,s)
    obtain ⟨L,len,covers,cert⟩ := good j k θ A ψ odd size matchPhase nt i
    have cap : N j ≤ Finset.univ.sup N := Finset.le_sup (Finset.mem_univ j)
    exact ⟨L,len.trans cap,covers,fun S m ↦ ⟨(cert S m).1.enlarge cap,(cert S m).2⟩⟩

end DimensionGrowth.Fourier
