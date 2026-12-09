# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Paleta’s Problem 57 on unbounded repair-cost spread of perfect codes

## Original statement

    Is the repair-cost spread unbounded among connected fully edge-repairable graphs? Equivalently, for every integer $M\ge 0$, does there exist a finite simple connected graph $\Gamma$ with at least one edge and at least one perfect code such that $\Gamma-e$ admits a perfect code for every edge $e$ and
    $$
    \sigma_R(\Gamma)=R_{\max}(\Gamma)-R_{\min}(\Gamma)>M?
    $$

## Source or original work

    Leonard M. Paleta, Maximum Edge Repair Costs of Perfect Codes, arXiv:2611.41121v1 (30 November 2026), DOI 10.48550/arXiv.2611.41121. §6, Problem 57, second clause, printed and PDF p. 19. [Problem 57](https://arxiv.org/pdf/2611.41121v1#page=19)

## Definitions and assumptions

    Write $\mathcal P(\Gamma)$ for the sets $C\subseteq V(\Gamma)$ such that each closed neighborhood $N_\Gamma[v]$ contains exactly one vertex of $C$. Deleting $e$ keeps the vertex set fixed. For $C\in\mathcal P(\Gamma)$, put
    $$
    r(\Gamma,C;e)=\min_{D\in\mathcal P(\Gamma-e)}|C\triangle D|,
    \qquad R(\Gamma,C)=\max_{e\in E(\Gamma)}r(\Gamma,C;e),
    $$
    with the empty minimum equal to $\infty$. Full edge-repairability means $\mathcal P(\Gamma-e)\ne\varnothing$ for every $e\in E(\Gamma)$, so all these costs are finite. The budgets $R_{\min}(\Gamma)$ and $R_{\max}(\Gamma)$ are the minimum and maximum of $R(\Gamma,C)$ as $C$ ranges over all perfect codes of $\Gamma$.
