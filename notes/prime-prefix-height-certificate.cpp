// Exhaustive certificate for the prime-prefix height through a finite cutoff.
//
// For each prime q, depth[q] is the largest number of vertices in a chain
// ending at q.  Its only possible predecessors are q / b^k, so the recurrence
// is exact once primes are processed in increasing order.  The sieve stores
// primality for all odd integers and depth only up to LIMIT / BASE, which is
// enough because every proper prefix of q is at most q / BASE.
//
// Example:
//   g++ -O3 -std=c++17 -Wall -Wextra -Wpedantic notes/prime-prefix-height-certificate.cpp -o /tmp/prime-prefix-height
//   /tmp/prime-prefix-height 2 1000000000

#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <string>
#include <vector>

class OddSieve {
 public:
  explicit OddSieve(uint32_t limit)
      : limit_(limit), bits_((static_cast<size_t>(limit / 2) + 64) / 64,
                              std::numeric_limits<uint64_t>::max()) {
    clear(1);
    for (uint32_t p = 3; static_cast<uint64_t>(p) * p <= limit_; p += 2) {
      if (!is_prime(p)) continue;
      const uint64_t step = static_cast<uint64_t>(2) * p;
      for (uint64_t m = static_cast<uint64_t>(p) * p; m <= limit_; m += step) {
        clear(static_cast<uint32_t>(m));
      }
    }
    const uint32_t last = limit_ / 2;
    const uint32_t used = (last + 1) & 63;
    if (used != 0) bits_.back() &= (uint64_t{1} << used) - 1;
  }

  bool is_prime(uint32_t n) const {
    if (n == 2) return true;
    if (n < 3 || (n & 1) == 0) return false;
    return (bits_[n / 2 / 64] >> (n / 2 % 64)) & 1;
  }

 private:
  void clear(uint32_t n) {
    bits_[n / 2 / 64] &= ~(uint64_t{1} << (n / 2 % 64));
  }

  uint32_t limit_;
  std::vector<uint64_t> bits_;
};

struct Result {
  uint32_t limit;
  uint32_t base;
  uint64_t prime_count;
  uint8_t height;
  uint32_t terminal;
  std::vector<uint32_t> chain;
};

Result compute(uint32_t base, uint32_t limit) {
  if (base < 2 || limit < 2) std::abort();

  OddSieve sieve(limit);
  const uint32_t stored_limit = limit / base;
  std::vector<uint8_t> depth(static_cast<size_t>(stored_limit) + 1, 0);
  uint64_t prime_count = 0;
  uint8_t best_height = 0;
  uint32_t best_terminal = 0;

  for (uint32_t q = 2; q <= limit; ++q) {
    if (!sieve.is_prime(q)) continue;
    ++prime_count;
    uint8_t best = 1;
    uint64_t multiplier = base;
    while (multiplier <= q) {
      const uint32_t p = static_cast<uint32_t>(q / multiplier);
      if (sieve.is_prime(p)) {
        assert(p <= stored_limit);
        const uint8_t candidate = static_cast<uint8_t>(depth[p] + 1);
        assert(candidate > depth[p]);
        if (candidate > best) best = candidate;
      }
      if (multiplier > q / base) break;
      multiplier *= base;
    }
    if (q <= stored_limit) depth[q] = best;
    if (best > best_height) {
      best_height = best;
      best_terminal = q;
    }
  }

  std::vector<uint32_t> chain;
  uint32_t q = best_terminal;
  uint8_t target = best_height;
  while (true) {
    chain.push_back(q);
    if (target == 1) break;
    bool found = false;
    uint64_t multiplier = base;
    while (multiplier <= q) {
      const uint32_t p = static_cast<uint32_t>(q / multiplier);
      if (sieve.is_prime(p) && depth[p] == target - 1) {
        q = p;
        --target;
        found = true;
        break;
      }
      if (multiplier > q / base) break;
      multiplier *= base;
    }
    assert(found);
  }
  std::reverse(chain.begin(), chain.end());
  return {limit, base, prime_count, best_height, best_terminal, chain};
}

int main(int argc, char** argv) {
  if (argc != 3) {
    std::cerr << "usage: prime-prefix-height-certificate BASE LIMIT\n";
    return 2;
  }
  const uint32_t base = std::stoul(argv[1]);
  const uint32_t limit = std::stoul(argv[2]);
  const Result result = compute(base, limit);
  std::cout << "base=" << result.base << " limit=" << result.limit
            << " primes=" << result.prime_count
            << " height=" << static_cast<unsigned>(result.height)
            << " terminal=" << result.terminal << "\nchain=";
  for (size_t i = 0; i < result.chain.size(); ++i) {
    if (i != 0) std::cout << ',';
    std::cout << result.chain[i];
  }
  std::cout << '\n';
}
