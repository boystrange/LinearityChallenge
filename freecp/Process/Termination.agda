{-# OPTIONS --rewriting --guardedness #-}
module Process.Termination where

open import Relation.Nullary
open import Data.Sum using (inj₁; inj₂)
open import Data.Nat using (ℕ; suc; z≤n; s≤s; _≤_; _<_; _+_)
import Data.Nat.Properties as Nat
open import Data.Product using (_×_; _,_; ∃; ∃-syntax; Σ-syntax)
open import Data.Nat.Induction using (<-wellFounded)
open import Induction.WellFounded
open import Relation.Binary.PropositionalEquality using (_≡_; sym; refl; cong₂)
open import Data.Product.Relation.Binary.Lex.Strict using (×-wellFounded)
import Data.Product.Relation.Binary.Lex.NonStrict

open import Type.Equivalence
open import Context.Base
open import Context.Permutations
open import Process.Base
open import Process.Congruence
open import Process.Reduction
open import Process.DeadlockFreedom

Measure : Set
Measure = ℕ × ℕ

_≺_ : Measure → Measure → Set
_≺_ = Data.Product.Relation.Binary.Lex.Strict.×-Lex _≡_ _<_ _<_

_≼_ : Measure → Measure → Set
_≼_ = Data.Product.Relation.Binary.Lex.NonStrict.×-Lex _≡_ _≤_ _≤_

≺-wellFounded : WellFounded _≺_
≺-wellFounded = ×-wellFounded <-wellFounded <-wellFounded

measure : ∀{n Σ μ Γ} (P : Proc {n} Σ μ Γ) → Measure
measure {μ = μ} P = μ , links P

≺-≼-trans : ∀{x y z} → x ≺ y → y ≼ z → x ≺ z
≺-≼-trans (inj₁ lt) (inj₁ (le , ne)) = inj₁ (Nat.<-trans lt (Nat.≤∧≢⇒< le ne))
≺-≼-trans (inj₁ lt) (inj₂ (refl , _)) = inj₁ lt
≺-≼-trans (inj₂ (refl , _)) (inj₁ (le , ne)) = inj₁ (Nat.≤∧≢⇒< le ne)
≺-≼-trans (inj₂ (refl , lt)) (inj₂ (refl , le)) = inj₂ (refl , Nat.<-≤-trans lt le)

⊒size : ∀{n Σ μ ν Γ} {P : Proc {n} Σ μ Γ} {Q : Proc Σ ν Γ} → P ⊒ Q → ν ≡ μ
⊒size (s-comm {μ = μ} {ν} eq p) = Nat.+-comm ν μ
⊒size (s-link eq p) = refl
⊒size (s-fail eq p q) = refl
⊒size (s-wait eq p q) = refl
⊒size (s-case eq p q) = refl
⊒size (s-select-l eq p q) = refl
⊒size (s-select-r eq p q) = refl
⊒size (s-join eq p q) = refl
⊒size (s-fork-l {μ = μ} {ν} {ω} eq p q r)
  rewrite Nat.+-assoc μ ν ω | Nat.+-comm ν ω | sym (Nat.+-assoc μ ω ν) = refl
⊒size (s-fork-r {μ = μ} {ν} {ω} eq p q r) rewrite Nat.+-assoc μ ν ω = refl
⊒size (s-put {μ = μ} {ν} {ω} eq p q)
  rewrite Nat.+-assoc μ ν ω | Nat.+-comm ν ω | sym (Nat.+-assoc μ ω ν) = refl
⊒size (s-get eq eq' p q) = refl
⊒size s-refl = refl
⊒size (s-tran pc pc') rewrite ⊒size pc' = ⊒size pc
⊒size (s-cong eq p pc pc') = cong₂ _+_ (⊒size pc) (⊒size pc')

⊒links : ∀{n Σ μ ν Γ} {P : Proc {n} Σ μ Γ} {Q : Proc Σ ν Γ} → P ⊒ Q → links Q ≤ links P
⊒links (s-comm {P = P} {Q} eq p) rewrite Nat.+-comm (links P) (links Q) = Nat.≤-refl
⊒links (s-link eq p) = Nat.≤-refl
⊒links (s-fail eq p q) = _≤_.z≤n
⊒links (s-wait eq p q) = _≤_.z≤n
⊒links (s-case eq p q) = _≤_.z≤n
⊒links (s-select-l eq p q) = _≤_.z≤n
⊒links (s-select-r eq p q) = _≤_.z≤n
⊒links (s-join eq p q) = _≤_.z≤n
⊒links (s-fork-l eq p q r) = _≤_.z≤n
⊒links (s-fork-r eq p q r) = _≤_.z≤n
⊒links (s-put eq p q) = _≤_.z≤n
⊒links (s-get eq eq' p q) = _≤_.z≤n
⊒links s-refl = Nat.≤-refl
⊒links (s-tran pc pc') = Nat.≤-trans (⊒links pc') (⊒links pc)
⊒links (s-cong eq p pc pc') = Nat.+-mono-≤ (⊒links pc) (⊒links pc')

⊒measure : ∀{n Σ μ ν Γ} {P : Proc {n} Σ μ Γ} {Q : Proc Σ ν Γ} → P ⊒ Q → measure Q ≼ measure P
⊒measure pc = inj₂ (⊒size pc , ⊒links pc)

↝measure : ∀{n Σ Γ Δ μ ν}{P : Proc {n} Σ μ Γ} {Q : Proc Σ ν Δ} {ℙ : Def Σ} → ℙ ⊢ P ↝ Q → measure Q ≺ measure P
↝measure (r-call x σ π) = inj₁ Nat.≤-refl
↝measure (r-link {μ = ℕ.zero} {ν} {P = P} eq eq' p) with +≈ p (≈trans (≈sym eq') eq ∷ [])
... | _ , p' , eq'' rewrite ↭links (↭concat p') P = inj₂ (refl , Nat.≤-refl)
↝measure (r-link {μ = suc μ} {ν} {P = P} eq eq' p) = inj₁ (s≤s (Nat.m≤n+m ν μ))
↝measure (r-close {μ = μ} {ν} eq p p₀) rewrite Nat.+-suc μ ν = inj₁ (Nat.m≤m+n (suc μ) ν)
↝measure (r-select-l eq p p₀ q₀) = inj₁ (s≤s Nat.≤-refl)
↝measure (r-select-r eq p p₀ q₀) = inj₁ (s≤s Nat.≤-refl)
↝measure (r-fork {μ = μ} {ν} {ω} eq p p₀ q q₀)
  rewrite Nat.+-assoc μ ν ω | Nat.+-suc μ (ν + ω) = inj₁ Nat.≤-refl
↝measure (r-put {μ₂ = μ₂} {ν} {ω} eq refl p p₀ q₀)
  rewrite Nat.+-assoc ν ω μ₂ | Nat.+-comm ω μ₂ = inj₁ Nat.≤-refl
↝measure (r-cut {ν = ν} {R = R} eq eqA eqC p red) with ↝measure red
... | inj₁ lt = inj₁ (Nat.+-monoˡ-< ν lt)
... | inj₂ (refl , lt) = inj₂ (refl , Nat.+-monoˡ-< (links R) lt)
↝measure (r-cong pc red) = ≺-≼-trans (↝measure red) (⊒measure pc)

record NonTerminating {n} {Σ} {μ} {Γ} (ℙ : Def Σ) (P : Proc {n} Σ μ Γ) : Set where
  coinductive
  field
    ν    : ℕ
    Δ    : Context n
    Q    : Proc Σ ν Δ
    red  : ℙ ⊢ P ↝ Q
    nt   : NonTerminating ℙ Q

Terminating : ∀{n Σ μ Γ} → Def Σ → Proc {n} Σ μ Γ → Set
Terminating ℙ P = ¬ NonTerminating ℙ P

strong-termination : ∀{n Σ μ Γ} (ℙ : Def Σ) (P : Proc {n} Σ μ Γ) → Terminating ℙ P
strong-termination {n} {Σ} ℙ P = aux P (≺-wellFounded (measure P))
  where
    aux : ∀{μ Γ} (P : Proc {n} Σ μ Γ) → Acc _≺_ (measure P) → Terminating ℙ P
    aux P (acc rs) nter = aux (NonTerminating.Q nter) (rs (↝measure (NonTerminating.red nter))) (NonTerminating.nt nter)



