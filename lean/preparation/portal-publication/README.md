# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Can Akhmet and Tilessov's filtered logistic orbit yield a bounded primitive?

## Original statement

    For a bi-infinite logistic orbit $\psi$ satisfying the assumptions below, define the step function and its exponential filter by
    
    $$\Omega_\psi(u)=\psi_{\lfloor u\rfloor},\qquad \Theta_\psi(s)=\int_{-\infty}^{s}e^{-2(s-u)}\Omega_\psi(u)\,du.$$
    
    Does there exist such an orbit $\psi$ for which the primitive
    
    $$I_\psi(t)=\int_0^t\Theta_\psi(s)\,ds=\int_0^t\int_{-\infty}^{s}e^{-2(s-u)}\Omega_\psi(u)\,du\,ds$$
    
    is bounded on $\mathbb R$? In other words, can one choose such an orbit and a finite constant $M$ such that $|I_\psi(t)|\le M$ for all $t\in\mathbb R$?

## Source or original work

    Marat Akhmet and Nurlan Tilessov, Integral of an Alpha Unpredictable Function, Mathematics, 2026. Page three, Section Two, the open question immediately after Equation Three.

## Definitions and assumptions

    The orbit $\psi\colon\mathbb Z\to[0,1]$ obeys
    
    $$\psi_{i+1}=\frac{98}{25}\,\psi_i(1-\psi_i)\qquad(i\in\mathbb Z).$$
    
    There are integer sequences $(\zeta_n)$ and $(\eta_n)$ both tending to $+\infty$, and a real $\varepsilon_0>0$, such that
    
    $$\lim_{n\to\infty}|\psi_{i+\zeta_n}-\psi_i|=0\quad(i\in\mathbb Z),\qquad |\psi_{\zeta_n+\eta_n}-\psi_{\eta_n}|\ge\varepsilon_0\quad(n\in\mathbb N).$$
    
    The return limit is uniform on each bounded interval of integer indices, since every such interval has finitely many indices.
